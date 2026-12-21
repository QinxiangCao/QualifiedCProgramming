import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem shape_head (p lo hi : Int) (h:lo<hi) : naive_C_Rules.Int64Array.seg_shape p (lo+1) hi |-- naive_C_Rules.Int64Array.missing_i_shape p lo lo hi := by
  rel_rw[naive_C_Rules.Int64Array.missing_i_shape_unfold p lo lo hi h]
  apply Automation.orp_intros_left
  entailer!

private noncomputable def canonical_solver_safety_wit_24 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_24 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_24 := by
  change canonical_solver_safety_wit_24
  unfold canonical_solver_safety_wit_24
  right
  intro text s n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have hb:=H13 i ⟨by omega,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩]
  have hu:Znth i pre_values 0+1≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth i pre_values 0+1 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_25 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_25 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_25 := by
  change canonical_solver_safety_wit_25
  unfold canonical_solver_safety_wit_25
  right
  intro text s n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have hb:=H11 i ⟨by omega,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩]
  have hu:Znth i pre_values 0+1≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth i pre_values 0+1 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_26 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_26 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_26 := by
  change canonical_solver_safety_wit_26
  unfold canonical_solver_safety_wit_26
  right
  intro text s n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  have hb:=H9 i ⟨by omega,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩]
  have hu:Znth i pre_values 0+1≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth i pre_values 0+1 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_27 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_27 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_27 := by
  change canonical_solver_safety_wit_27
  unfold canonical_solver_safety_wit_27
  right
  intro text s n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have hb:=H10 i ⟨by omega,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩]
  have hu:Znth i pre_values 0+1≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth i pre_values 0+1 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_28 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_28 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_28 := by
  change canonical_solver_safety_wit_28
  unfold canonical_solver_safety_wit_28
  right
  intro text s n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hb:=H12 i ⟨by omega,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩]
  have hu:Znth i pre_values 0+1≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth i pre_values 0+1 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_29 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_29 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_29 := by
  change canonical_solver_safety_wit_29
  unfold canonical_solver_safety_wit_29
  right
  intro text s n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hb:=H14 i ⟨by omega,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩]
  have hu:Znth i pre_values 0+1≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth i pre_values 0+1 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_30 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> ((0 : Int)))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> ((0 : Int)))
  ** (naive_C_Rules.CharArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ”
)

theorem proof_of_solver_safety_wit_30 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_30 := by
  change canonical_solver_safety_wit_30
  unfold canonical_solver_safety_wit_30
  right
  intro text s n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hb:=H14 i ⟨by omega,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩]
  have hu:Znth i pre_values 0+0≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth i pre_values 0+0 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_50 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_50 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_50 := by
  change canonical_solver_safety_wit_50
  unfold canonical_solver_safety_wit_50
  right
  intro text s n term pre pp pre_values pp_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have ha:=H9 i ⟨by omega,by omega⟩
  have hb:=H10 (i-1) ⟨by omega,by omega⟩
  have hc:=triangular_bound (i-1) ⟨by omega,by omega⟩
  simp only[Int.sub_zero]
  have hu:Znth (i-1) pp_values 0+Znth i pre_values 0≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth (i-1) pp_values 0+Znth i pre_values 0 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_54 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_54 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_54 := by
  change canonical_solver_safety_wit_54
  unfold canonical_solver_safety_wit_54
  right
  intro text s n term pre pp pre_values pp_values terms old_next L H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have ha:=H11 n ⟨by omega,by omega⟩
  have hb:=H11 (L-1) ⟨by omega,by omega⟩
  have hca:=triangular_bound n ⟨by omega,by omega⟩
  have hcb:=triangular_bound (L-1) ⟨by omega,by omega⟩
  have hu:Znth n pp_values 0-Znth (L-1) pp_values 0≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth n pp_values 0-Znth (L-1) pp_values 0 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_60 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_60 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_safety_wit_60 := by
  change canonical_solver_safety_wit_60
  unfold canonical_solver_safety_wit_60
  right
  intro text s n term pre pp pre_values pp_values terms old_next L H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have ha:=H11 n ⟨by omega,by omega⟩
  have hb:=H11 (L-1) ⟨by omega,by omega⟩
  have hca:=triangular_bound n ⟨by omega,by omega⟩
  have hcb:=triangular_bound (L-1) ⟨by omega,by omega⟩
  have hc:=H11 (n-L) ⟨by omega,by omega⟩
  have hcc:=triangular_bound (n-L) ⟨by omega,by omega⟩
  have hu:Znth n pp_values 0-Znth (L-1) pp_values 0-Znth (n-L) pp_values 0≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth n pp_values 0-Znth (L-1) pp_values 0-Znth (n-L) pp_values 0 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = ((0 : Int) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((0 : Int) + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((0 : Int) + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((0 : Int) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) ,
  (naive_C_Rules.Int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = ((0 : Int) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((0 : Int) + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((0 : Int) + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((0 : Int) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro text n term pre pp H1 H2 H3 H4 H5 H6
  have hp:=prefix_initial text
  have hl:Zlength ([0]:List Int)=1 := rfl
  have hb:∀ k,0≤k ∧ k<1 → 0≤Znth k ([0]:List Int) 0 ∧ Znth k ([0]:List Int) 0≤k := by intro k hk;exact prefix_bounds text [0] hp k hk
  Exists ([0]:List Int)
  sep_apply (naive_C_Rules.Int64Array.seg_single pre 0 0)
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre 0 (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg_shape pre (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int), EX old_next : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro text n term pre pp pre_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  sep_apply (shape_head pre (i+1) (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_4_1 := by
  change canonical_solver_entail_wit_4_1
  unfold canonical_solver_entail_wit_4_1
  right
  intro text n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hv:Vowel (Znth i text 0) := by unfold Vowel;omega
  have hp:=prefix_step text pre_values i 1 H12 (by omega) H14 (by rw[if_pos hv])
  have hl:Zlength (pre_values++[Znth i pre_values 0+1])=(i+1)+1 := by rw[LIS.snoc_length,H12]
  have hb:∀ k,0≤k ∧ k<(i+1)+1 → 0≤Znth k (pre_values++[Znth i pre_values 0+1]) 0 ∧ Znth k (pre_values++[Znth i pre_values 0+1]) 0≤k := by intro k hk;exact prefix_bounds text _ hp k ⟨hk.1,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩,Int.add_zero]
  have he:replace_Znth (i+1) (Znth i pre_values 0+1) (pre_values++[old_next])=(pre_values++[Znth i pre_values 0+1]) := by rw[←H12,replace_snoc]
  rw[he]
  Exists (pre_values++[Znth i pre_values 0+1])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pre ((i+1)+1) (pre_values++[Znth i pre_values 0+1]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre (i+1) (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_4_2 := by
  change canonical_solver_entail_wit_4_2
  unfold canonical_solver_entail_wit_4_2
  right
  intro text n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hv:Vowel (Znth i text 0) := by unfold Vowel;omega
  have hp:=prefix_step text pre_values i 1 H10 (by omega) H12 (by rw[if_pos hv])
  have hl:Zlength (pre_values++[Znth i pre_values 0+1])=(i+1)+1 := by rw[LIS.snoc_length,H10]
  have hb:∀ k,0≤k ∧ k<(i+1)+1 → 0≤Znth k (pre_values++[Znth i pre_values 0+1]) 0 ∧ Znth k (pre_values++[Znth i pre_values 0+1]) 0≤k := by intro k hk;exact prefix_bounds text _ hp k ⟨hk.1,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩,Int.add_zero]
  have he:replace_Znth (i+1) (Znth i pre_values 0+1) (pre_values++[old_next])=(pre_values++[Znth i pre_values 0+1]) := by rw[←H10,replace_snoc]
  rw[he]
  Exists (pre_values++[Znth i pre_values 0+1])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pre ((i+1)+1) (pre_values++[Znth i pre_values 0+1]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre (i+1) (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_4_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_4_3 := by
  change canonical_solver_entail_wit_4_3
  unfold canonical_solver_entail_wit_4_3
  right
  intro text n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have hv:Vowel (Znth i text 0) := by unfold Vowel;omega
  have hp:=prefix_step text pre_values i 1 H8 (by omega) H10 (by rw[if_pos hv])
  have hl:Zlength (pre_values++[Znth i pre_values 0+1])=(i+1)+1 := by rw[LIS.snoc_length,H8]
  have hb:∀ k,0≤k ∧ k<(i+1)+1 → 0≤Znth k (pre_values++[Znth i pre_values 0+1]) 0 ∧ Znth k (pre_values++[Znth i pre_values 0+1]) 0≤k := by intro k hk;exact prefix_bounds text _ hp k ⟨hk.1,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩,Int.add_zero]
  have he:replace_Znth (i+1) (Znth i pre_values 0+1) (pre_values++[old_next])=(pre_values++[Znth i pre_values 0+1]) := by rw[←H8,replace_snoc]
  rw[he]
  Exists (pre_values++[Znth i pre_values 0+1])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pre ((i+1)+1) (pre_values++[Znth i pre_values 0+1]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre (i+1) (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_4_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_4_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_4_4 := by
  change canonical_solver_entail_wit_4_4
  unfold canonical_solver_entail_wit_4_4
  right
  intro text n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have hv:Vowel (Znth i text 0) := by unfold Vowel;omega
  have hp:=prefix_step text pre_values i 1 H9 (by omega) H11 (by rw[if_pos hv])
  have hl:Zlength (pre_values++[Znth i pre_values 0+1])=(i+1)+1 := by rw[LIS.snoc_length,H9]
  have hb:∀ k,0≤k ∧ k<(i+1)+1 → 0≤Znth k (pre_values++[Znth i pre_values 0+1]) 0 ∧ Znth k (pre_values++[Znth i pre_values 0+1]) 0≤k := by intro k hk;exact prefix_bounds text _ hp k ⟨hk.1,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩,Int.add_zero]
  have he:replace_Znth (i+1) (Znth i pre_values 0+1) (pre_values++[old_next])=(pre_values++[Znth i pre_values 0+1]) := by rw[←H9,replace_snoc]
  rw[he]
  Exists (pre_values++[Znth i pre_values 0+1])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pre ((i+1)+1) (pre_values++[Znth i pre_values 0+1]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre (i+1) (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_4_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_4_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_4_5 := by
  change canonical_solver_entail_wit_4_5
  unfold canonical_solver_entail_wit_4_5
  right
  intro text n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hv:Vowel (Znth i text 0) := by unfold Vowel;omega
  have hp:=prefix_step text pre_values i 1 H11 (by omega) H13 (by rw[if_pos hv])
  have hl:Zlength (pre_values++[Znth i pre_values 0+1])=(i+1)+1 := by rw[LIS.snoc_length,H11]
  have hb:∀ k,0≤k ∧ k<(i+1)+1 → 0≤Znth k (pre_values++[Znth i pre_values 0+1]) 0 ∧ Znth k (pre_values++[Znth i pre_values 0+1]) 0≤k := by intro k hk;exact prefix_bounds text _ hp k ⟨hk.1,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩,Int.add_zero]
  have he:replace_Znth (i+1) (Znth i pre_values 0+1) (pre_values++[old_next])=(pre_values++[Znth i pre_values 0+1]) := by rw[←H11,replace_snoc]
  rw[he]
  Exists (pre_values++[Znth i pre_values 0+1])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pre ((i+1)+1) (pre_values++[Znth i pre_values 0+1]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre (i+1) (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_4_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_4_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_4_6 := by
  change canonical_solver_entail_wit_4_6
  unfold canonical_solver_entail_wit_4_6
  right
  intro text n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hv:Vowel (Znth i text 0) := by unfold Vowel;omega
  have hp:=prefix_step text pre_values i 1 H13 (by omega) H15 (by rw[if_pos hv])
  have hl:Zlength (pre_values++[Znth i pre_values 0+1])=(i+1)+1 := by rw[LIS.snoc_length,H13]
  have hb:∀ k,0≤k ∧ k<(i+1)+1 → 0≤Znth k (pre_values++[Znth i pre_values 0+1]) 0 ∧ Znth k (pre_values++[Znth i pre_values 0+1]) 0≤k := by intro k hk;exact prefix_bounds text _ hp k ⟨hk.1,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩,Int.add_zero]
  have he:replace_Znth (i+1) (Znth i pre_values 0+1) (pre_values++[old_next])=(pre_values++[Znth i pre_values 0+1]) := by rw[←H13,replace_snoc]
  rw[he]
  Exists (pre_values++[Znth i pre_values 0+1])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pre ((i+1)+1) (pre_values++[Znth i pre_values 0+1]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre (i+1) (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_4_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_entail_wit_4_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_4_7 := by
  change canonical_solver_entail_wit_4_7
  unfold canonical_solver_entail_wit_4_7
  right
  intro text n term pre pp pre_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hv:¬Vowel (Znth i text 0) := by unfold Vowel;omega
  have hp:=prefix_step text pre_values i 0 H13 (by omega) H15 (by rw[if_neg hv])
  simp only[Int.add_zero] at hp
  have hl:Zlength (pre_values++[Znth i pre_values 0])=(i+1)+1 := by rw[LIS.snoc_length,H13]
  have hb:∀ k,0≤k ∧ k<(i+1)+1 → 0≤Znth k (pre_values++[Znth i pre_values 0]) 0 ∧ Znth k (pre_values++[Znth i pre_values 0]) 0≤k := by intro k hk;exact prefix_bounds text _ hp k ⟨hk.1,by omega⟩
  simp only[Int.sub_zero,LIS.snoc_old pre_values old_next i ⟨by omega,by omega⟩,Int.add_zero]
  have he:replace_Znth (i+1) (Znth i pre_values 0) (pre_values++[old_next])=(pre_values++[Znth i pre_values 0]) := by rw[←H13,replace_snoc]
  rw[he]
  Exists (pre_values++[Znth i pre_values 0])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pre ((i+1)+1) (pre_values++[Znth i pre_values 0]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre (i+1) (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg_shape pre (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int), EX old_pp0 : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values_2 (0 : Int))))
  ** (naive_C_Rules.Int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values_2)
  ** (((pp + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pp0))
  ** (naive_C_Rules.Int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
  ** (naive_C_Rules.Int64Array.missing_i pre (0 : Int) (0 : Int) (i + 1) pre_values)
  ** (naive_C_Rules.Int64Array.full_shape term n)
|--
  EX pre_values_2 : (List Int),
  “ ((Znth (0 : Int) pre_values_2 (0 : Int)) = (Znth ((0 : Int) - (0 : Int)) pre_values (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro text n term pre pp pre_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have he:i=n := by omega
  subst i
  Exists pre_values
  entailer!

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (naive_C_Rules.Int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values)
  ** (((pp + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (naive_C_Rules.Int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (((@Zlength Int) (pp_values)) = 1) ” &&
  “ ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values_2 (0 : Int))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) 1 pp_values)
  ** (naive_C_Rules.Int64Array.seg_shape pp 1 (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) ,
forall (PreH1 : ((Znth (0 : Int) pre_values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) pre_values (0 : Int)) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH9 : (VowelPrefixCounts text pre_values)) ,
  (naive_C_Rules.Int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (naive_C_Rules.Int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values)
  ** (((pp + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (naive_C_Rules.Int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (((@Zlength Int) (pp_values)) = 1) ” &&
  “ ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values_2 (0 : Int))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) 1 pp_values)
  ** (naive_C_Rules.Int64Array.seg_shape pp 1 (n + 1))
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro text n term pre pp pre_values H1 H2 H3 H4 H5 H6 H7 H8 H9
  have hp:=totals_initial pre_values
  have hl:Zlength ([Znth 0 pre_values 0]:List Int)=1 := rfl
  simp only[Int.zero_mul,Int.add_zero]
  have hm:=naive_C_Rules.Int64Array.missing_i_merge_to_full pre 0 (n+1) (Znth 0 pre_values 0) pre_values ⟨by omega,by omega⟩
  simp only[Int.zero_mul,Int.add_zero] at hm
  sep_apply hm
  rw[replace_Znth_Znth 0 pre_values 0]
  have hs:=naive_C_Rules.Int64Array.seg_single pp 0 (Znth 0 pre_values 0)
  simp only[Int.zero_mul,Int.add_zero] at hs
  sep_apply hs
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pp 0 (n+1) (by omega))
  simp only[Int.zero_add]
  Exists pre_values ([Znth 0 pre_values 0]:List Int)
  entailer!

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (((@Zlength Int) (pp_values)) = 1)) (PreH8 : ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values (0 : Int)))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) 1 pp_values)
  ** (naive_C_Rules.Int64Array.seg_shape pp 1 (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) 1 pp_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pp 1 (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (((@Zlength Int) (pp_values)) = 1)) (PreH8 : ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values (0 : Int)))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro text n pre_values pp_values H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  have hb:∀ k,0≤k ∧ k<1 → 0≤Znth k pp_values 0 ∧ Znth k pp_values 0≤Z.quot (k*(k+1)) 2 := by
    intro k hk
    exact totals_quot_bounds pre_values pp_values (by omega) (by intro j hj;exact H6 j ⟨hj.1,by omega⟩) H10 k ⟨hk.1,by omega⟩
  exact ⟨hb,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) i pp_values)
  ** (naive_C_Rules.Int64Array.seg_shape pp i (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int), EX old_next : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) i pp_values_2)
  ** (((pp + (i * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (naive_C_Rules.Int64Array.missing_i_shape pp i i (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.Int64Array.seg_shape pp (i + 1) (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape term n)
|--
  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pp i i (n + 1))
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro text n term pp pre_values pp_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  sep_apply (shape_head pp i (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.Int64Array.full pp (i + 1) ((@replace_Znth Int) (i) (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ((pp_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pp i i (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) (i + 1) pp_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pp (i + 1) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.Int64Array.full pp (i + 1) ((@replace_Znth Int) (i) (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ((pp_values ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.missing_i_shape pp i i (n + 1))
|--
  EX pp_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values_2) ”
  &&  (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) (i + 1) pp_values_2)
  ** (naive_C_Rules.Int64Array.seg_shape pp (i + 1) (n + 1))
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro text n term pp pre_values pp_values old_next i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  let v:=Znth (i-1) pp_values 0+Znth i pre_values 0
  have hp:=totals_step pre_values pp_values i H8 (by omega) H12
  change PrefixCountTotals pre_values (pp_values++[v]) at hp
  have hl:Zlength (pp_values++[v])=i+1 := by rw[LIS.snoc_length,H8]
  have hb:∀ k,0≤k ∧ k<i+1 → 0≤Znth k (pp_values++[v]) 0 ∧ Znth k (pp_values++[v]) 0≤Z.quot (k*(k+1)) 2 := by
    intro k hk
    exact totals_quot_bounds pre_values _ (by omega) (by intro j hj;exact H9 j ⟨hj.1,by omega⟩) hp k ⟨hk.1,by omega⟩
  simp only[Int.sub_zero]
  have he:replace_Znth i v (pp_values++[old_next])=pp_values++[v] := by rw[←H8,replace_snoc]
  rw[he]
  Exists (pp_values++[v])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pp (i+1) (pp_values++[v]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pp i (n+1) (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.seg pp (0 : Int) i pp_values)
  ** (naive_C_Rules.Int64Array.seg_shape pp i (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values_2)
) ∨
(
forall (text : (List Int)) (n : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (text)) + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro text n pre_values pp_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  exact ⟨(fun k hk=>H11 k ⟨hk.1,by omega⟩),hh.2⟩

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full_shape term n)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int), EX terms : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (terms)) = (1 - 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (1 - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ” &&
  “ (PrettyTermPrefix text terms) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values_2)
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) (1 - 1) terms)
  ** (naive_C_Rules.Int64Array.seg_shape term (1 - 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  (naive_C_Rules.Int64Array.full_shape term n)
|--
  EX terms : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (terms)) = (1 - 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (1 - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ” &&
  “ (PrettyTermPrefix text terms) ”
  &&  (naive_C_Rules.Int64Array.seg term (0 : Int) (1 - 1) terms)
  ** (naive_C_Rules.Int64Array.seg_shape term (1 - 1) n)
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  right
  intro text n term pre_values pp_values H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have hp:PrettyTermPrefix text [] := by intro k hk;have h0:Zlength ([]:List Int)=0 := rfl;omega
  have hb:∀ k:Int,0≤k ∧ k<0 → 0≤Znth k ([]:List Int) 0 ∧ Znth k ([]:List Int) 0≤n*n := by intro k hk;omega
  Exists ([]:List Int)
  sep_apply (naive_C_Rules.Int64Array.full_shape_to_seg_shape term n)
  simp only[Int.sub_self]
  rel_rw[naive_C_Rules.Int64Array.seg_empty term 0 0]
  entailer!

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) (L - 1) terms)
  ** (naive_C_Rules.Int64Array.seg_shape term (L - 1) n)
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int), EX terms_2 : (List Int), EX old_next : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= L) ” &&
  “ (L <= n) ” &&
  “ (((@Zlength Int) (terms_2)) = (L - 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms_2 (0 : Int))) ∧ ((Znth k terms_2 (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ” &&
  “ (PrettyTermPrefix text terms_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values_2)
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) (L - 1) terms_2)
  ** (((term + ((L - 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (naive_C_Rules.Int64Array.missing_i_shape term (L - 1) (L - 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.Int64Array.seg_shape term ((L - 1) + 1) n)
|--
  (naive_C_Rules.Int64Array.missing_i_shape term (L - 1) (L - 1) n)
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  right
  intro text n term pre_values pp_values terms L H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  sep_apply (shape_head term (L-1) n (by omega))
  entailer!

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.Int64Array.full term ((L - 1) + 1) ((@replace_Znth Int) ((L - 1)) ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ((terms ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int), EX terms_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= (L + 1)) ” &&
  “ ((L + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (terms_2)) = ((L + 1) - 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((L + 1) - 1))) -> (((0 : Int) <= (Znth k terms_2 (0 : Int))) ∧ ((Znth k terms_2 (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ” &&
  “ (PrettyTermPrefix text terms_2) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values_2)
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) ((L + 1) - 1) terms_2)
  ** (naive_C_Rules.Int64Array.seg_shape term ((L + 1) - 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.Int64Array.full term ((L - 1) + 1) ((@replace_Znth Int) ((L - 1)) ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ((terms ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  EX terms_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= (L + 1)) ” &&
  “ ((L + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (terms_2)) = ((L + 1) - 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((L + 1) - 1))) -> (((0 : Int) <= (Znth k terms_2 (0 : Int))) ∧ ((Znth k terms_2 (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ” &&
  “ (PrettyTermPrefix text terms_2) ”
  &&  (naive_C_Rules.Int64Array.seg term (0 : Int) ((L + 1) - 1) terms_2)
  ** (naive_C_Rules.Int64Array.seg_shape term ((L + 1) - 1) n)
)

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  right
  intro text n term pre_values pp_values terms old_next L H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  let v:=Znth n pp_values 0-Znth (L-1) pp_values 0-Znth (n-L) pp_values 0
  have hv:v=PrettyTerm text L := term_formula text pre_values pp_values n L H3.symm H8 H9 ⟨H5,H6⟩ H13 H14
  have hp:=term_prefix_step text terms L v H7 H15 hv
  have hl:Zlength (terms++[v])=L := by rw[LIS.snoc_length,H7];omega
  have hb:∀ k,0≤k ∧ k<L → 0≤Znth k (terms++[v]) 0 ∧ Znth k (terms++[v]) 0≤n*n := by
    intro k hk
    have he:Znth k (terms++[v]) 0=PrettyTerm text (k+1) := by have hh:=hp (k+1) ⟨by omega,by omega⟩;simpa only[Int.add_sub_cancel] using hh
    rw[he]
    have hbd:=term_bounds text (k+1) ⟨by omega,by omega⟩
    rw[←H3] at hbd
    exact hbd
  have he:replace_Znth (L-1) v (terms++[old_next])=terms++[v] := by rw[←H7,replace_snoc]
  rw[he]
  Exists (terms++[v])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg term ((L-1)+1) (terms++[v]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head term (L-1) n (by omega))
  simp only[Int.sub_add_cancel,Int.add_sub_cancel]
  entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
  ** (naive_C_Rules.Int64Array.seg term (0 : Int) (L - 1) terms)
  ** (naive_C_Rules.Int64Array.seg_shape term (L - 1) n)
|--
  EX terms_2 : (List Int), EX real_out : R,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib.Spec  text real_out) ” &&
  “ (PrettyTerms text terms_2 real_out) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.full term n terms_2)
  ** (naive_C_Rules.Int64Array.full_shape pre (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) pre_values)
  ** (naive_C_Rules.Int64Array.full pp (n + 1) pp_values)
|--
  EX real_out : R,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib.Spec  text real_out) ” &&
  “ (PrettyTerms text terms real_out) ”
  &&  (naive_C_Rules.Int64Array.full_shape pre (n + 1))
  ** (naive_C_Rules.Int64Array.full_shape pp (n + 1))
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro text n pre pp pre_values pp_values terms L H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  obtain ⟨out,hs,hp⟩:=final_result text terms (by omega) H16
  Exists out
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape pre (n+1) pre_values)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape pp (n+1) pp_values)
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_proof_manual
