import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_feasible_entail_wit_1 : Prop :=
(
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) ,
forall (PreH1 : (1 <= mv)) (PreH2 : (mv <= 300000)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 300000)) (PreH5 : ((0 : Int) <= x)) (PreH6 : (x < mv)) (PreH7 : (((@Zlength Int) (values)) = nv)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (0 : Int) (0 : Int)) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) ,
forall (PreH1 : (1 <= mv)) (PreH2 : (mv <= 300000)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 300000)) (PreH5 : ((0 : Int) <= x)) (PreH6 : (x < mv)) (PreH7 : (((@Zlength Int) (values)) = nv)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.feasible_entail_wit_1 := by
  change canonical_feasible_entail_wit_1
  unfold canonical_feasible_entail_wit_1
  right
  intro nv mv values x H1 H2 H3 H4 H5 H6 H7 H8 state hh
  exact ⟨prefix_zero mv x values (by omega),hh.2⟩

private noncomputable def canonical_feasible_entail_wit_2_1 : Prop :=
(
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (naive_C_Rules.IntArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int))) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.feasible_entail_wit_2_1 := by
  change canonical_feasible_entail_wit_2_1
  unfold canonical_feasible_entail_wit_2_1
  right
  intro nv mv values x i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hv:=H14 i ⟨H12,H4⟩
  exact ⟨greedy_raise mv x i last values (by omega) (by omega) H15 hv ⟨H9,H10⟩ H1 (Or.inl H3),hh.2⟩

private noncomputable def canonical_feasible_entail_wit_2_2 : Prop :=
(
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (naive_C_Rules.IntArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.feasible_entail_wit_2_2 := by
  change canonical_feasible_entail_wit_2_2
  unfold canonical_feasible_entail_wit_2_2
  right
  intro nv mv values x i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hv:=H14 i ⟨H12,H4⟩
  exact ⟨greedy_keep mv x i last values (by omega) (by omega) H15 hv H1 H2,hh.2⟩

private noncomputable def canonical_feasible_entail_wit_2_3 : Prop :=
(
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (naive_C_Rules.IntArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int))) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.feasible_entail_wit_2_3 := by
  change canonical_feasible_entail_wit_2_3
  unfold canonical_feasible_entail_wit_2_3
  right
  intro nv mv values x i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hv:=H14 i ⟨H12,H4⟩
  have he:=rem_once (Znth i values 0+x) mv (by omega) (by omega)
  rw[he] at H1
  exact ⟨greedy_raise mv x i last values (by omega) (by omega) H15 hv ⟨H9,H10⟩ H2 (Or.inr H1),hh.2⟩

private noncomputable def canonical_feasible_entail_wit_2_4 : Prop :=
(
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (naive_C_Rules.IntArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_2_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.feasible_entail_wit_2_4 := by
  change canonical_feasible_entail_wit_2_4
  unfold canonical_feasible_entail_wit_2_4
  right
  intro nv mv values x i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have hv:=H13 i ⟨H11,H3⟩
  have hl:=H14.2.1
  exact ⟨greedy_keep mv x i last values (by omega) (by omega) H14 hv H1 (by omega),hh.2⟩

private noncomputable def canonical_feasible_entail_wit_2_5 : Prop :=
(
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) >= last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (naive_C_Rules.IntArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) >= last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_2_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.feasible_entail_wit_2_5 := by
  change canonical_feasible_entail_wit_2_5
  unfold canonical_feasible_entail_wit_2_5
  right
  intro nv mv values x i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hv:=H14 i ⟨H12,H4⟩
  exact ⟨greedy_wrap_keep mv x i last values (by omega) (by omega) H15 hv ⟨H9,H10⟩ H2 H3 H1,hh.2⟩

private noncomputable def canonical_feasible_return_wit_1 : Prop :=
(
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= mv)) (PreH3 : (mv <= 300000)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 300000)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < mv)) (PreH8 : (((@Zlength Int) (values)) = nv)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH12 : (GreedyPrefixState mv values x i last)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 ≠ (0 : Int)) ↔ (Feasible mv values x)) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= mv)) (PreH3 : (mv <= 300000)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 300000)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < mv)) (PreH8 : (((@Zlength Int) (values)) = nv)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH12 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ ((1 ≠ (0 : Int)) ↔ (Feasible mv values x)) ”
  &&  emp
)

theorem proof_of_feasible_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.feasible_return_wit_1 := by
  change canonical_feasible_return_wit_1
  unfold canonical_feasible_return_wit_1
  right
  intro nv mv values x i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have he : i=Zlength values := by omega
  rw[he] at H12
  have hf:=greedy_done mv x last values (by omega) H12
  exact ⟨⟨fun _=>hf,fun _=>by decide⟩,hh.2⟩

private noncomputable def canonical_feasible_return_wit_2 : Prop :=
(
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) < last)) (PreH2 : (((Znth i values (0 : Int)) + x) < mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (naive_C_Rules.IntArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) ≠ (0 : Int)) ↔ (Feasible mv values x)) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (naive_C_Rules.IntArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) < last)) (PreH2 : (((Znth i values (0 : Int)) + x) < mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (((0 : Int) ≠ (0 : Int)) ↔ (Feasible mv values x)) ”
  &&  emp
)

theorem proof_of_feasible_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.feasible_return_wit_2 := by
  change canonical_feasible_return_wit_2
  unfold canonical_feasible_return_wit_2
  right
  intro nv mv values x i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have hv:=H13 i ⟨H11,H3⟩
  have hf:=greedy_failure mv x i last values (by omega) H8 hv.1 (by omega) H1 H2 H14
  exact ⟨⟨fun h=>False.elim (h rfl),fun h=>False.elim (hf h)⟩,hh.2⟩

private noncomputable def canonical_solver_safety_wit_7 : Prop :=
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”
)

theorem proof_of_solver_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.solver_safety_wit_7 := by
  change canonical_solver_safety_wit_7
  unfold canonical_solver_safety_wit_7
  right
  intro modulus values nn mm input lo hi ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hb:=midpoint_bounds lo hi H11 H4
  have h : Z.quot (lo+hi) 2-1≤2147483647 ∧ -2147483648≤Z.quot (lo+hi) 2-1 := by omega
  exact h

private noncomputable def canonical_solver_safety_wit_9 : Prop :=
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
)

theorem proof_of_solver_safety_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.solver_safety_wit_9 := by
  change canonical_solver_safety_wit_9
  unfold canonical_solver_safety_wit_9
  right
  intro modulus values nn mm input lo hi ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hb:=midpoint_bounds lo hi H11 H4
  have h : Z.quot (lo+hi) 2+1≤2147483647 ∧ -2147483648≤Z.quot (lo+hi) 2+1 := by omega
  exact h

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) ,
forall (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= 300000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH6 : (nn = ((@Zlength Int) (values)))) (PreH7 : (mm = modulus)) ,
  (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ (nn = ((@Zlength Int) (values))) ” &&
  “ (mm = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 300000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 300000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= modulus) ” &&
  “ ((-1) <= (mm - 1)) ” &&
  “ ((mm - 1) < modulus) ” &&
  “ ((0 : Int) <= ((mm - 1) + 1)) ” &&
  “ ((0 : Int) <= (mm - 1)) ” &&
  “ ((mm - 1) < modulus) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus))) ” &&
  “ (SearchState modulus values (0 : Int) (mm - 1) (mm - 1)) ”
  &&  (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) ,
forall (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= 300000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH6 : (nn = ((@Zlength Int) (values)))) (PreH7 : (mm = modulus)) ,
  TT && emp 
|--
  “ (SearchState modulus values (0 : Int) (modulus - 1) (modulus - 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro modulus values nn mm H1 H2 H3 H4 H5 H6 H7 state hh
  exact ⟨search_initial modulus values H1 (by omega) H5,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (naive_C_Rules.IntArray.full input nn values)
|--
  “ (nn = ((@Zlength Int) (values))) ” &&
  “ (mm = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 300000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 300000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= modulus) ” &&
  “ ((-1) <= ((Z.quot (lo + hi) 2) - 1)) ” &&
  “ (((Z.quot (lo + hi) 2) - 1) < modulus) ” &&
  “ (lo <= (((Z.quot (lo + hi) 2) - 1) + 1)) ” &&
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < modulus) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus))) ” &&
  “ (SearchState modulus values lo ((Z.quot (lo + hi) 2) - 1) (Z.quot (lo + hi) 2)) ”
  &&  (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (SearchState modulus values lo ((Z.quot (lo + hi) 2) - 1) (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < modulus) ” &&
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ” &&
  “ (lo <= (((Z.quot (lo + hi) 2) - 1) + 1)) ” &&
  “ (((Z.quot (lo + hi) 2) - 1) < modulus) ” &&
  “ ((-1) <= ((Z.quot (lo + hi) 2) - 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  right
  intro modulus values nn mm lo hi ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hb:=midpoint_bounds lo hi H11 H4
  have hs:=search_yes modulus values lo hi ans (Z.quot (lo+hi) 2) H19 (H3.mp H20)
  exact ⟨hs,(show Z.quot (lo+hi) 2<modulus by omega),(show 0≤Z.quot (lo+hi) 2 by omega),
    (show lo≤(Z.quot (lo+hi) 2-1)+1 by omega),(show Z.quot (lo+hi) 2-1<modulus by omega),
    (show -1≤Z.quot (lo+hi) 2-1 by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (naive_C_Rules.IntArray.full input nn values)
|--
  “ (nn = ((@Zlength Int) (values))) ” &&
  “ (mm = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 300000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 300000) ” &&
  “ ((0 : Int) <= ((Z.quot (lo + hi) 2) + 1)) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= modulus) ” &&
  “ ((-1) <= hi) ” &&
  “ (hi < modulus) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= (hi + 1)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < modulus) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus))) ” &&
  “ (SearchState modulus values ((Z.quot (lo + hi) 2) + 1) hi ans) ”
  &&  (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ (SearchState modulus values ((Z.quot (lo + hi) 2) + 1) hi ans) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= (hi + 1)) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= modulus) ” &&
  “ ((0 : Int) <= ((Z.quot (lo + hi) 2) + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  right
  intro modulus values nn mm lo hi ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hb:=midpoint_bounds lo hi H11 H4
  have hf : ¬Feasible modulus values (Z.quot (lo+hi) 2) := fun h=>(H3.mpr h) H20
  have hs:=search_no modulus values lo hi ans (Z.quot (lo+hi) 2) H19 hf
  exact ⟨hs,(show Z.quot (lo+hi) 2+1≤hi+1 by omega),(show Z.quot (lo+hi) 2+1≤modulus by omega),
    (show 0≤Z.quot (lo+hi) 2+1 by omega),hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> ((0 : Int)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib.Spec  modulus values ans) ”
  &&  (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> ((0 : Int)))
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib.Spec  modulus values ans) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro modulus values nn mm lo hi ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  exact ⟨search_done modulus values lo hi ans H16 H1,hh.2⟩

private noncomputable def canonical_solver_partial_solve_wit_1_pure : Prop :=
  (
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nn)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < modulus))) ” &&
  “ ((Z.quot (lo + hi) 2) < modulus) ” &&
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (mm <= INT_MAX)) (PreH5 : (nn <= INT_MAX)) (PreH6 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (mm >= INT_MIN)) (PreH11 : (nn >= INT_MIN)) (PreH12 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH13 : (lo <= hi)) (PreH14 : (nn = ((@Zlength Int) (values)))) (PreH15 : (mm = modulus)) (PreH16 : (1 <= modulus)) (PreH17 : (modulus <= 300000)) (PreH18 : (1 <= ((@Zlength Int) (values)))) (PreH19 : (((@Zlength Int) (values)) <= 300000)) (PreH20 : ((0 : Int) <= lo)) (PreH21 : (lo <= modulus)) (PreH22 : ((-1) <= hi)) (PreH23 : (hi < modulus)) (PreH24 : (lo <= (hi + 1))) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans < modulus)) (PreH27 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH28 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < modulus) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nn)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < modulus))) ”
)

theorem proof_of_solver_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal.solver_partial_solve_wit_1_pure := by
  change canonical_solver_partial_solve_wit_1_pure
  unfold canonical_solver_partial_solve_wit_1_pure
  right
  intro modulus values nn mm input lo hi ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 state hh
  have hb:=midpoint_bounds lo hi H20 H13
  exact ⟨(show 0≤Z.quot (lo+hi) 2 by omega),(show Z.quot (lo+hi) 2<modulus by omega),fun j hj=>H27 j (by omega)⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_proof_manual
