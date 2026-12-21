import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  (naive_C_Rules.IntArray.full m k (ChainLengths (chains)))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (Pre n chains) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n))) ” &&
  “ (k = ((@Zlength (List Int)) (chains))) ” &&
  “ (p = (usable_prefix (chains))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (PrefixExtractionCost (chains) ((0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full m k (ChainLengths (chains)))
) ∨
(
forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (PrefixExtractionCost (chains) ((0 : Int)))) ” &&
  “ (p <= n) ” &&
  “ (1 <= p) ” &&
  “ (k <= n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  left
  intro chains n m k p H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  have hc:=collection_bounds n chains H1 H6
  have hp:=usable_bounds n chains H1 H6
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (Pre n chains) := by
    first | assumption | rfl | omega
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n))) := by
    first | assumption | rfl | omega
  have hp4 : (k = ((@Zlength (List Int)) (chains))) := by
    first | assumption | rfl | omega
  have hp5 : (p = (usable_prefix (chains))) := by
    first | assumption | rfl | omega
  have hp6 : (1 <= k) := by
    first | assumption | rfl | omega
  have hp7 : (k <= n) := by
    first | assumption | rfl | omega
  have hp8 : (1 <= p) := by
    first | assumption | rfl | omega
  have hp9 : (p <= n) := by
    first | assumption | rfl | omega
  have hp10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n))) := by
    first | assumption | rfl | omega
  have hp11 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega
  have hp12 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega
  have hp13 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega
  have hp14 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega
  have hp15 : ((0 : Int) = (PrefixExtractionCost (chains) ((0 : Int)))) := by
    first | assumption | rfl | omega
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (naive_C_Rules.IntArray.full m k (ChainLengths (chains)))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (Pre n chains) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n))) ” &&
  “ (k = ((@Zlength (List Int)) (chains))) ” &&
  “ (p = (usable_prefix (chains))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ ((0 : Int) <= (ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1))) ” &&
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) <= n) ” &&
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) = (PrefixExtractionCost (chains) ((i + 1)))) ”
  &&  (naive_C_Rules.IntArray.full m k (ChainLengths (chains)))
) ∨
(
forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  TT && emp 
|--
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) = (PrefixExtractionCost (chains) ((i + 1)))) ” &&
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) <= n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  left
  intro chains n m k p i ops H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hstep:=prefix_cost_step chains i (by omega)
  have hb:=prefix_cost_bounds n chains (i+1) H2 H4
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (Pre n chains) := by
    first | assumption | rfl | omega
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n))) := by
    first | assumption | rfl | omega
  have hp4 : (k = ((@Zlength (List Int)) (chains))) := by
    first | assumption | rfl | omega
  have hp5 : (p = (usable_prefix (chains))) := by
    first | assumption | rfl | omega
  have hp6 : (1 <= k) := by
    first | assumption | rfl | omega
  have hp7 : (k <= n) := by
    first | assumption | rfl | omega
  have hp8 : (1 <= p) := by
    first | assumption | rfl | omega
  have hp9 : (p <= n) := by
    first | assumption | rfl | omega
  have hp10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n))) := by
    first | assumption | rfl | omega
  have hp11 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp12 : ((i + 1) <= k) := by
    first | assumption | rfl | omega
  have hp13 : ((0 : Int) <= (ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1))) := by
    first | assumption | rfl | omega
  have hp14 : ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) <= n) := by
    first | assumption | rfl | omega
  have hp15 : ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) = (PrefixExtractionCost (chains) ((i + 1)))) := by
    first | assumption | rfl | omega
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (naive_C_Rules.IntArray.full m k (ChainLengths (chains)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec  n chains ((ops - (p - 1)) + (n - p))) ”
  &&  (naive_C_Rules.IntArray.full m k (ChainLengths (chains)))
) ∨
(
forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec  n chains ((ops - (p - 1)) + (n - p))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  left
  intro chains n m k p i ops H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hi:i=Zlength chains:=by omega
  have hcost:ops=n-Zlength chains:=by rw[H17,hi,prefix_cost_full n chains H2 H4]
  have hoptimal:SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec n chains ((ops-(p-1))+(n-p)):=by
    rw[hcost,H7]
    exact optimal n chains H2 H4
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec  n chains ((ops - (p - 1)) + (n - p))) := by
    first | assumption | rfl | omega
  exact ⟨hp0,hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_proof_manual
