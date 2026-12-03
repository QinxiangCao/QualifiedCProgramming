import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_entail_wit_1 : Prop :=
(
forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 50000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (values))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (1000000000 * (0 : Int))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 50000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (values))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro values n H1 H2 H3 H4 H5 state hh
  refine ⟨?_,?_,hh.2⟩
  · change 0=AUXLib.sum (sublist 0 0 values)
    rw[Zsublist_nil values 0 0 (by omega)]
    rfl
  · intro k hk;exact H3 k (by omega)

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
(
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((sum_2 + (Znth i values (0 : Int))) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((i + 1)) (values))))) ” &&
  “ ((0 : Int) <= (sum_2 + (Znth i values (0 : Int)))) ” &&
  “ ((sum_2 + (Znth i values (0 : Int))) <= (1000000000 * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  TT && emp 
|--
  “ ((sum_2 + (Znth i values (0 : Int))) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((i + 1)) (values))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro values n i sum_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have hp:=prefix_sum_step values i (by omega)
  change sum_2=AUXLib.sum (sublist 0 i values) at H9
  refine ⟨?_,hh.2⟩
  change sum_2+Znth i values 0=AUXLib.sum (sublist 0 (i+1) values)
  omega

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
(
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ (sum_2 = (ListLib.sum (values))) ” &&
  “ ((0 : Int) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * n)) ” &&
  “ ((Z.quot sum_2 n) = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ ((0 : Int) <= (Z.quot sum_2 n)) ” &&
  “ ((Z.quot sum_2 n) <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (PrefixImbalance (values) ((0 : Int)))) ” &&
  “ (((-1000000000) * (0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (1000000000 * (0 : Int))) ” &&
  “ ((0 : Int) = (PrefixTransportCost (values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((1000000000 * (0 : Int)) * (0 : Int))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  TT && emp 
|--
  “ ((0 : Int) = (PrefixTransportCost (values) ((0 : Int)))) ” &&
  “ ((0 : Int) = (PrefixImbalance (values) ((0 : Int)))) ” &&
  “ ((Z.quot sum_2 n) <= 1000000000) ” &&
  “ ((0 : Int) <= (Z.quot sum_2 n)) ” &&
  “ ((Z.quot sum_2 n) = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ (sum_2 = (ListLib.sum (values))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro values n i sum_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have hi:i=Zlength values := by omega
  change sum_2=AUXLib.sum (sublist 0 i values) at H9
  rw[hi,sublist_self values (Zlength values) rfl] at H9
  have hq:Z.quot sum_2 n=sum_2/n := Int.tdiv_eq_ediv_of_nonneg H10
  have hn:0≤sum_2/n := Int.ediv_nonneg H10 (by omega)
  have hs:sum_2≤1000000000*n := by omega
  have hu:=Int.ediv_le_ediv (by omega : 0<n) hs
  rw[Int.mul_ediv_cancel (1000000000:Int) (by omega)] at hu
  refine ⟨(prefix_cost_zero values).symm,(prefix_zero values).symm,?_,?_,?_,H9,hh.2⟩
  · change Z.quot sum_2 n≤1000000000;rw[hq];exact hu
  · change 0≤Z.quot sum_2 n;rw[hq];exact hn
  · change Z.quot sum_2 n=Z.quot (AUXLib.sum values) n
    rw[H9]

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
(
forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ (sum_2 = (ListLib.sum (values))) ” &&
  “ ((0 : Int) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * n)) ” &&
  “ (target = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ ((0 : Int) <= target) ” &&
  “ (target <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1)))) ” &&
  “ (((-1000000000) * (i + 1)) <= (balance + ((Znth i values (0 : Int)) - target))) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) <= (1000000000 * (i + 1))) ” &&
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) = (PrefixTransportCost (values) ((i + 1)))) ” &&
  “ ((0 : Int) <= (answer + (-(balance + ((Znth i values (0 : Int)) - target))))) ” &&
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) <= ((1000000000 * (i + 1)) * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  TT && emp 
|--
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) <= ((1000000000 * (i + 1)) * (i + 1))) ” &&
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) = (PrefixTransportCost (values) ((i + 1)))) ” &&
  “ (((-1000000000) * (i + 1)) <= (balance + ((Znth i values (0 : Int)) - target))) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal.solver_entail_wit_4_1 := by
  change canonical_solver_entail_wit_4_1
  unfold canonical_solver_entail_wit_4_1
  right
  intro values n sum_2 target i balance answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hx:=H6 i (by omega)
  have hn:0≤AUXLib.sum values := by change sum_2=AUXLib.sum values at H8;omega
  have htarget:target=AUXLib.sum values/Zlength values := by
    change target=Z.quot (AUXLib.sum values) n at H11
    have hq:Z.quot (AUXLib.sum values) n=AUXLib.sum values/n := Int.tdiv_eq_ediv_of_nonneg hn
    rw[hq,←H5] at H11
    exact H11
  have hp:=prefix_step values i (by omega)
  have hb:balance+(Znth i values 0-target)=PrefixImbalance values (i+1) := by rw[H16,htarget];omega
  have hc:=prefix_cost_step values i H14
  rw[←hb,abs_of_neg H1,←H19] at hc
  refine ⟨?_,hc.symm,?_,hb,hh.2⟩
  · change answer+(-(balance+(Znth i values 0-target)))≤1000000000*(i+1)*(i+1)
    nlinarith
  · change -1000000000*(i+1)≤balance+(Znth i values 0-target)
    omega

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
(
forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ (sum_2 = (ListLib.sum (values))) ” &&
  “ ((0 : Int) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * n)) ” &&
  “ (target = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ ((0 : Int) <= target) ” &&
  “ (target <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1)))) ” &&
  “ (((-1000000000) * (i + 1)) <= (balance + ((Znth i values (0 : Int)) - target))) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) <= (1000000000 * (i + 1))) ” &&
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) = (PrefixTransportCost (values) ((i + 1)))) ” &&
  “ ((0 : Int) <= (answer + (balance + ((Znth i values (0 : Int)) - target)))) ” &&
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) <= ((1000000000 * (i + 1)) * (i + 1))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  TT && emp 
|--
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) <= ((1000000000 * (i + 1)) * (i + 1))) ” &&
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) = (PrefixTransportCost (values) ((i + 1)))) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal.solver_entail_wit_4_2 := by
  change canonical_solver_entail_wit_4_2
  unfold canonical_solver_entail_wit_4_2
  right
  intro values n sum_2 target i balance answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hx:=H6 i (by omega)
  have hn:0≤AUXLib.sum values := by change sum_2=AUXLib.sum values at H8;omega
  have htarget:target=AUXLib.sum values/Zlength values := by
    change target=Z.quot (AUXLib.sum values) n at H11
    have hq:Z.quot (AUXLib.sum values) n=AUXLib.sum values/n := Int.tdiv_eq_ediv_of_nonneg hn
    rw[hq,←H5] at H11
    exact H11
  have hp:=prefix_step values i (by omega)
  have hb:balance+(Znth i values 0-target)=PrefixImbalance values (i+1) := by rw[H16,htarget];omega
  have hc:=prefix_cost_step values i H14
  rw[←hb,abs_of_nonneg H1,←H19] at hc
  refine ⟨?_,hc.symm,hb,hh.2⟩
  change answer+(balance+(Znth i values 0-target))≤1000000000*(i+1)*(i+1)
  nlinarith

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  (naive_C_Rules.Int64Array.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib.Spec  values answer) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib.Spec  values answer) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro values n sum_2 target i balance answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hi:i=Zlength values-1 := by omega
  have he:answer=Cost values := by rw[hi] at H18;exact H18
  have hs:BalancedState values := ⟨H6.1.1,Forall.iff_forall_mem.mpr (fun x hx=>(H6.2.1.mem hx).1),H6.2.2⟩
  refine ⟨?_,hh.2⟩
  rw[he]
  exact optimal values hs

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_proof_manual
