import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (PrefixSum (values) ((0 : Int)))) ” &&
  “ (((-10000) * (0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (0 : Int))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (PrefixSum (values) ((0 : Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro values n H1 H2 H3 H4 state hh
  exact ⟨(prefix_zero values).symm,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((total + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (total + (Znth i values (0 : Int)))) ” &&
  “ ((total + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  TT && emp 
|--
  “ (((-10000) * (i + 1)) <= (total + (Znth i values (0 : Int)))) ” &&
  “ ((total + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro values n i total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  have hx := H5 i ⟨H6,H1⟩
  have hp := prefix_step values i (by omega)
  rw [←H8] at hp
  have hb : -10000*(i+1)≤total+Znth i values 0 := by omega
  exact ⟨hb,hp.symm,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values (0 : Int)) ” &&
  “ (total = (PrefixSum (values) (n))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro values n i total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have hi : i=n := by omega
  rw [hi] at H9
  have ht : total=PrefixSum values (Zlength values) := by rw [H5];exact H9
  exact ⟨zero_spec values total ht H1,H9,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * (Z.quot total 3))) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (PrefixSum (values) ((0 : Int)))) ” &&
  “ ((0 : Int) = (FirstCutCount (values) ((Z.quot total 3)) ((0 : Int)))) ” &&
  “ ((0 : Int) = (ValidPairCount (values) ((Z.quot total 3)) ((0 : Int)))) ” &&
  “ (((-10000) * (0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (100000 * (0 : Int))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  TT && emp 
|--
  “ ((0 : Int) = (ValidPairCount (values) ((Z.quot total 3)) ((0 : Int)))) ” &&
  “ ((0 : Int) = (FirstCutCount (values) ((Z.quot total 3)) ((0 : Int)))) ” &&
  “ ((0 : Int) = (PrefixSum (values) ((0 : Int)))) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total = (3 * (Z.quot total 3))) ” &&
  “ (total = (PrefixSum (values) (n))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro values n i total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have hi : i=n := by omega
  rw [hi] at H9 H10
  have ht : total=3*Z.quot total 3 := (Int.mul_tdiv_cancel_of_tmod_eq_zero H1).symm
  exact ⟨(pair_zero values (Z.quot total 3)).symm,(first_zero values (Z.quot total 3)).symm,
    (prefix_zero values).symm,H10,ht,H9,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((ways + first) = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= (first + 1)) ” &&
  “ ((first + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (ways + first)) ” &&
  “ ((ways + first) <= (100000 * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ ((ways + first) = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (third = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  right
  intro values n total third i run first ways H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp := prefix_step values i (by omega)
  rw [←H15] at hp
  have hx := H8 i (by omega)
  have hf := first_step values third i H13
  have hw := pair_step values third i H13
  rw [←H16,hp] at hf
  rw [←H17,←H16,hp] at hw
  rw [if_pos H1] at hf
  rw [if_pos H2] at hw
  exact ⟨hw.symm,hf.symm,H1.symm.trans hp.symm,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= (first + 1)) ” &&
  “ ((first + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ (third <= (10000 * (i + 1))) ” &&
  “ (((-10000) * (i + 1)) <= third) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (third = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  right
  intro values n total third i run first ways H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hp := prefix_step values i (by omega)
  rw [←H14] at hp
  have hx := H7 i (by omega)
  have hf := first_step values third i H12
  have hw := pair_step values third i H12
  rw [←H15,hp] at hf
  rw [←H16,←H15,hp] at hw
  rw [if_pos H1] at hf
  have hfirst : first=0 := by omega
  have hway : ValidPairCount values third (i+1)=ways := by
    rw [hfirst] at hw
    split at hw <;> omega
  have hb : third≤10000*(i+1) ∧ -10000*(i+1)≤third := by omega
  exact ⟨hb.1,hb.2,hway.symm,hf.symm,H1.symm.trans hp.symm,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= (first + 1)) ” &&
  “ ((first + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ (third <= (10000 * (i + 1))) ” &&
  “ (((-10000) * (i + 1)) <= third) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (third = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_5_3 := by
  change canonical_solver_entail_wit_5_3
  unfold canonical_solver_entail_wit_5_3
  right
  intro values n total third i run first ways H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp := prefix_step values i (by omega)
  rw [←H15] at hp
  have hx := H8 i (by omega)
  have hf := first_step values third i H13
  have hw := pair_step values third i H13
  rw [←H16,hp] at hf
  rw [←H17,←H16,hp] at hw
  rw [if_pos H1] at hf
  rw [if_neg H2,Int.add_zero] at hw
  have hb : third≤10000*(i+1) ∧ -10000*(i+1)≤third := by omega
  exact ⟨hb.1,hb.2,hw.symm,hf.symm,H1.symm.trans hp.symm,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((ways + first) = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first <= (i + 1)) ” &&
  “ ((0 : Int) <= (ways + first)) ” &&
  “ ((ways + first) <= (100000 * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ ((2 * third) <= (10000 * (i + 1))) ” &&
  “ (((-10000) * (i + 1)) <= (2 * third)) ” &&
  “ ((ways + first) = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((2 * third) = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_5_4 := by
  change canonical_solver_entail_wit_5_4
  unfold canonical_solver_entail_wit_5_4
  right
  intro values n total third i run first ways H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp := prefix_step values i (by omega)
  rw [←H15] at hp
  have hx := H8 i (by omega)
  have hf := first_step values third i H13
  have hw := pair_step values third i H13
  rw [←H16,hp] at hf
  rw [←H17,←H16,hp] at hw
  rw [if_neg H1,Int.add_zero] at hf
  rw [if_pos H2] at hw
  have hb : 2*third≤10000*(i+1) ∧ -10000*(i+1)≤2*third := by omega
  exact ⟨hb.1,hb.2,hw.symm,hf.symm,H2.symm.trans hp.symm,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first <= (i + 1)) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_5_5 := by
  change canonical_solver_entail_wit_5_5
  unfold canonical_solver_entail_wit_5_5
  right
  intro values n total third i run first ways H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hp := prefix_step values i (by omega)
  rw [←H14] at hp
  have hx := H7 i (by omega)
  have hf := first_step values third i H12
  have hw := pair_step values third i H12
  rw [←H15,hp] at hf
  rw [←H16,←H15,hp] at hw
  rw [if_neg H1,Int.add_zero] at hf
  have hfirst : first=0 := by omega
  have hway : ValidPairCount values third (i+1)=ways := by
    rw [hfirst] at hw
    split at hw <;> omega
  exact ⟨hway.symm,hf.symm,hp.symm,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first <= (i + 1)) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_entail_wit_5_6 := by
  change canonical_solver_entail_wit_5_6
  unfold canonical_solver_entail_wit_5_6
  right
  intro values n total third i run first ways H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp := prefix_step values i (by omega)
  rw [←H15] at hp
  have hx := H8 i (by omega)
  have hf := first_step values third i H13
  have hw := pair_step values third i H13
  rw [←H16,hp] at hf
  rw [←H17,←H16,hp] at hw
  rw [if_neg H1,Int.add_zero] at hf
  rw [if_neg H2,Int.add_zero] at hw
  have hb : -10000*(i+1)≤run+Znth i values 0 := by omega
  exact ⟨hb,hw.symm,hf.symm,hp.symm,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : (total = (PrefixSum (values) (n)))) (PreH7 : (total = (3 * third))) (PreH8 : (((-10000) * n) <= total)) (PreH9 : (total <= (10000 * n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (run = (PrefixSum (values) (i)))) (PreH13 : (first = (FirstCutCount (values) (third) (i)))) (PreH14 : (ways = (ValidPairCount (values) (third) (i)))) (PreH15 : (((-10000) * i) <= run)) (PreH16 : (run <= (10000 * i))) (PreH17 : ((0 : Int) <= first)) (PreH18 : (first <= i)) (PreH19 : ((0 : Int) <= ways)) (PreH20 : (ways <= (100000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values ways) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : (total = (PrefixSum (values) (n)))) (PreH7 : (total = (3 * third))) (PreH8 : (((-10000) * n) <= total)) (PreH9 : (total <= (10000 * n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (run = (PrefixSum (values) (i)))) (PreH13 : (first = (FirstCutCount (values) (third) (i)))) (PreH14 : (ways = (ValidPairCount (values) (third) (i)))) (PreH15 : (((-10000) * i) <= run)) (PreH16 : (run <= (10000 * i))) (PreH17 : ((0 : Int) <= first)) (PreH18 : (first <= i)) (PreH19 : ((0 : Int) <= ways)) (PreH20 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values ways) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro values n total third i run first ways H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hi : i=Zlength values-1 := by omega
  rw [hi] at H14
  have ht : PrefixSum values (Zlength values)=3*third := by rw [H4,←H6,H7]
  exact ⟨final_spec values third ways (by omega) ht H14,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_proof_manual
