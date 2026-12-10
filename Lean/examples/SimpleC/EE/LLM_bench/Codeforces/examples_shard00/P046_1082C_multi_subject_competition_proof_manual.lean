import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_safety_wit_8 : Prop :=
(
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals)
|--
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ”
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals)
|--
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_safety_wit_8 := by
  change canonical_solver_safety_wit_8
  unfold canonical_solver_safety_wit_8
  right
  intro students raw a n m sorted raw_sorted totals total i j «prefix» __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have hj:=H15 j (by omega)
  have hb:=H16 j (by omega)
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_safety_wit_17 : Prop :=
(
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (naive_C_Rules.Int64Array.full total (n + 1) totals)
  ** (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
|--
  “ (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) ”
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (naive_C_Rules.Int64Array.full total (n + 1) totals)
  ** (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
|--
  “ (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) ”
)

theorem proof_of_solver_safety_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_safety_wit_17 := by
  change canonical_solver_safety_wit_17
  unfold canonical_solver_safety_wit_17
  right
  intro students raw a n m sorted raw_sorted totals total i j «prefix» __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 state hh
  have hj:=H16 j (by omega)
  have hb:=H17 j (by omega)
  have ht:=H25 (j+1-i) (by omega)
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** (naive_C_Rules.Int64Array.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (CompetitionOuterState sorted_2 (0 : Int) totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= ((0 : Int) * 10000)))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full retval (n + 1) totals)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (sorted)))) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))) (0 : Int)) <= ((0 : Int) * 10000)))) ” &&
  “ (CompetitionOuterState sorted (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_1
  left
  intro students raw a n m retval sorted raw_sorted __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hb:=candidate_bounds_permutation students sorted m __default H1 H11
  have hPure :
    ((1 <= ((@Zlength (Int × Int)) (sorted)))) ∧
    ((((@Zlength (Int × Int)) (sorted)) <= 100000)) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) ∧
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (sorted)))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) ∧
    (((0 : Int) <= (0 : Int))) ∧
    (((0 : Int) <= ((@Zlength (Int × Int)) (sorted)))) ∧
    ((CompetitionOuterState sorted (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (sorted)))) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))) (0 : Int)) <= ((0 : Int) * 10000))))) ∧ True := by
    refine ⟨?_,?_,?_,H1,H2,rfl,?_,hb,?_,?_,outer_initial sorted,?_,True.intro⟩
    · change 1≤Zlength sorted;omega
    · change Zlength sorted≤100000;omega
    · intro k hk;exact H11 k (by omega)
    · intro k hk;exact H5 k (by omega)
    · change (0:Int)≤0;omega
    · change 0≤Zlength sorted;omega
    · intro k hk
      have hz:Znth k (repeat_Z (0:Int) (Zlength sorted+1)) 0=0 := repeat_zero (Zlength sorted+1) k
      change 0≤Znth k _ 0 ∧ Znth k _ 0≤0*10000
      rw[hz]
      omega
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11, hPure12⟩
  Exists sorted raw_sorted (repeat_Z (0 : Int) (n+1))
  entailer!

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ (((-10000) * (i - i)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (i - i))) ” &&
  “ (CompetitionInnerState sorted_2 i i (0 : Int) totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= (i * 10000)))) ” &&
  “ forall (k : Int), ((((i - i) < k) ∧ (k <= n)) -> ((Znth k totals_2 (0 : Int)) <= (i * 10000))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((i - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ” &&
  “ (CompetitionInnerState students i i (0 : Int) totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_2
  left
  intro students raw a n m sorted raw_sorted totals total i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hPure :
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (students)))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) ∧
    ((i <= i)) ∧
    ((((-10000) * (i - i)) <= (0 : Int))) ∧
    (((0 : Int) <= (10000 * (i - i)))) ∧
    ((CompetitionInnerState sorted i i (0 : Int) totals)) ∧
    (forall (k : Int), ((((i - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ∧ True := by
    refine ⟨H10,H11,?_,?_,?_,?_,?_,?_,inner_initial sorted i totals H18,?_,True.intro⟩
    · change Zlength sorted=Zlength students;omega
    · intro k hk;exact H14 k (by omega)
    · intro k hk;exact H15 k (by omega)
    · change i≤i;omega
    · change -10000*(i-i)≤(0:Int);omega
    · change (0:Int)≤10000*(i-i);omega
    · intro k hk;exact (H19 k (by omega)).2
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10⟩
  Exists sorted raw_sorted totals
  entailer!

private noncomputable def canonical_solver_entail_wit_3_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (naive_C_Rules.Int64Array.full total (n + 1) ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)))
  ** (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ” &&
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i))) ” &&
  “ (CompetitionInnerState sorted_2 i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= ((j + 1) * 10000)))) ” &&
  “ forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= n)) -> ((Znth k totals_2 (0 : Int)) <= (i * 10000))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  TT && emp 
|--
  “ forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int)) <= (i * 10000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int)) <= ((j + 1) * 10000)))) ” &&
  “ (CompetitionInnerState students i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals))) ” &&
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i))) ” &&
  “ (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_3_1
  left
  intro students raw a n m sorted raw_sorted totals total i j «prefix» __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  have hj:=H16 j (by omega)
  have hi:=H16 i (by omega)
  have hb:=H17 j (by omega)
  have hraw: -10000≤Znth (2*j+1) raw_sorted 0 ∧ Znth (2*j+1) raw_sorted 0≤10000 := by omega
  rw[Znth_indep sorted j __default (0,0) (by omega)] at hj
  rw[Znth_indep sorted i __default (0,0) (by omega)] at hi
  have he:CandidateSubject sorted j=CandidateSubject sorted i := by unfold CandidateSubject;omega
  have hskill:Znth (2*j+1) raw_sorted 0=CandidateSkill sorted j := hj.2
  have hs:=inner_step_positive sorted i j «prefix» totals H24 (by omega) he (by rw[←hskill];exact H1)
  rw[←hskill] at hs
  have hPure :
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (students)))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) ∧
    ((i <= (j + 1))) ∧
    (((j + 1) <= ((@Zlength (Int × Int)) (students)))) ∧
    ((((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) ∧
    (((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i)))) ∧
    ((CompetitionInnerState sorted i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int)) <= ((j + 1) * 10000))))) ∧
    (forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int)) <= (i * 10000)))) ∧ True := by
    refine ⟨H12,H13,?_,?_,?_,?_,?_,?_,?_,hs,?_,?_,True.intro⟩
    · change Zlength sorted=Zlength students;omega
    · intro k hk;exact H16 k (by omega)
    · intro k hk;exact H17 k (by omega)
    · change i≤j+1;omega
    · change j+1≤Zlength students;omega
    · change -10000*(j+1-i)≤«prefix»+Znth (2*j+1) raw_sorted 0;omega
    · change «prefix»+Znth (2*j+1) raw_sorted 0≤10000*(j+1-i);omega
    · intro k hk
      have hlen:=H24.2.2.2.2.2.2.1
      have ht:=H25 k (by omega)
      change 0≤Znth k _ 0 ∧ Znth k _ 0≤(j+1)*10000
      by_cases heq:k=j+1-i
      · subst k
        rw[Znth_replace_Znth_Same 0 totals _ _ (by omega)]
        have hu:=H26 (j+1-i) (by omega)
        omega
      · rw[Znth_replace_Znth_Diff 0 totals _ k _ (by omega) (by omega) (Ne.symm heq)]
        omega
    · intro k hk
      have hlen:=H24.2.2.2.2.2.2.1
      rw[Znth_replace_Znth_Diff 0 totals _ k _ (by omega) (by omega) (by omega)]
      exact H26 k (by omega)
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11, hPure12⟩
  Exists sorted raw_sorted (replace_Znth (j+1-i) (Znth (j+1-i) totals 0 + («prefix» + Znth (2*j+1) raw_sorted 0)) totals)
  entailer!

private noncomputable def canonical_solver_entail_wit_3_2 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ” &&
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i))) ” &&
  “ (CompetitionInnerState sorted_2 i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= ((j + 1) * 10000)))) ” &&
  “ forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= n)) -> ((Znth k totals_2 (0 : Int)) <= (i * 10000))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  TT && emp 
|--
  “ forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= ((j + 1) * 10000)))) ” &&
  “ (CompetitionInnerState students i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) totals) ” &&
  “ (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_3_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_3_2
  left
  intro students raw a n m sorted raw_sorted totals total i j «prefix» __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  have hj:=H16 j (by omega)
  have hi:=H16 i (by omega)
  have hb:=H17 j (by omega)
  have hraw: -10000≤Znth (2*j+1) raw_sorted 0 ∧ Znth (2*j+1) raw_sorted 0≤10000 := by omega
  rw[Znth_indep sorted j __default (0,0) (by omega)] at hj
  rw[Znth_indep sorted i __default (0,0) (by omega)] at hi
  have he:CandidateSubject sorted j=CandidateSubject sorted i := by unfold CandidateSubject;omega
  have hskill:Znth (2*j+1) raw_sorted 0=CandidateSkill sorted j := hj.2
  have hs:=inner_step_nonpositive sorted i j «prefix» totals H24 (by omega) he (by rw[←hskill];exact H1)
  rw[←hskill] at hs
  have hPure :
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (students)))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) ∧
    ((i <= (j + 1))) ∧
    (((j + 1) <= ((@Zlength (Int × Int)) (students)))) ∧
    ((((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) ∧
    (((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i)))) ∧
    ((CompetitionInnerState sorted i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) totals)) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= ((j + 1) * 10000))))) ∧
    (forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ∧ True := by
    refine ⟨H12,H13,?_,?_,?_,?_,?_,?_,?_,hs,?_,?_,True.intro⟩
    · change Zlength sorted=Zlength students;omega
    · intro k hk;exact H16 k (by omega)
    · intro k hk;exact H17 k (by omega)
    · change i≤j+1;omega
    · change j+1≤Zlength students;omega
    · change -10000*(j+1-i)≤«prefix»+Znth (2*j+1) raw_sorted 0;omega
    · change «prefix»+Znth (2*j+1) raw_sorted 0≤10000*(j+1-i);omega
    · intro k hk
      have ht:=H25 k (by omega)
      change 0≤Znth k totals 0 ∧ Znth k totals 0≤(j+1)*10000
      omega
    · intro k hk;exact H26 k (by omega)
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11, hPure12⟩
  Exists sorted raw_sorted totals
  entailer!

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ (CompetitionOuterState sorted_2 j totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= (j * 10000)))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  TT && emp 
|--
  “ (CompetitionOuterState students j totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_4_1
  left
  intro students raw a n m sorted raw_sorted totals total i j «prefix» __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have ho:=inner_finish sorted i j «prefix» totals H22 (Or.inl (by omega))
  have hPure :
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (students)))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) ∧
    (((0 : Int) <= j)) ∧
    ((CompetitionOuterState sorted j totals)) ∧ True := by
    refine ⟨H10,H11,?_,?_,?_,?_,ho,True.intro⟩
    · change Zlength sorted=Zlength students;omega
    · intro k hk;exact H14 k (by omega)
    · intro k hk;exact H15 k (by omega)
    · change 0≤j;omega
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7⟩
  Exists sorted raw_sorted totals
  entailer!

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ (CompetitionOuterState sorted_2 j totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= (j * 10000)))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  TT && emp 
|--
  “ (CompetitionOuterState students j totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_4_2
  left
  intro students raw a n m sorted raw_sorted totals total i j «prefix» __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  have hj:=H15 j (by omega)
  have hi:=H15 i (by omega)
  rw[Znth_indep sorted j __default (0,0) (by omega)] at hj
  rw[Znth_indep sorted i __default (0,0) (by omega)] at hi
  have he:CandidateSubject sorted j≠CandidateSubject sorted i := by unfold CandidateSubject;omega
  have ho:=inner_finish sorted i j «prefix» totals H23 (Or.inr he)
  have hPure :
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (students)))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) ∧
    (forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) ∧
    (((0 : Int) <= j)) ∧
    ((CompetitionOuterState sorted j totals)) ∧ True := by
    refine ⟨H11,H12,?_,?_,?_,?_,ho,True.intro⟩
    · change Zlength sorted=Zlength students;omega
    · intro k hk;exact H15 k (by omega)
    · intro k hk;exact H16 k (by omega)
    · change 0≤j;omega
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7⟩
  Exists sorted raw_sorted totals
  entailer!

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted_2 __default))) <= 10000)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted_2 n totals_2) ” &&
  “ (CompetitionAnswerPrefix totals_2 n (1 - 1) (0 : Int)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals_2 (0 : Int))) ∧ ((Znth p totals_2 (0 : Int)) <= (n * 10000)))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (((@Zlength (Int × Int)) (students)) * 10000)))) ” &&
  “ (CompetitionAnswerPrefix totals n (1 - 1) (0 : Int)) ” &&
  “ (CompetitionOuterState students n totals) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_5
  left
  intro students raw a n m sorted raw_sorted totals total i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hi:i=n := by omega
  rw[hi] at H18 H19
  have hlen:Zlength totals=n+1 := by have :=H18.2.1;omega
  have ha:=answer_initial totals n (by omega) hlen
  have hPure :
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (students)))) ∧
    (forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) ∧
    (forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) ∧
    ((1 <= 1)) ∧
    ((1 <= (((@Zlength (Int × Int)) (students)) + 1))) ∧
    (((0 : Int) <= (0 : Int))) ∧
    (((0 : Int) <= (((@Zlength (Int × Int)) (students)) * 10000))) ∧
    ((CompetitionOuterState sorted ((@Zlength (Int × Int)) (students)) totals)) ∧
    ((CompetitionAnswerPrefix totals ((@Zlength (Int × Int)) (students)) (1 - 1) (0 : Int))) ∧
    (forall (p : Int), ((((0 : Int) <= p) ∧ (p <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (((@Zlength (Int × Int)) (students)) * 10000))))) ∧ True := by
    refine ⟨H10,H11,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
    · change Zlength sorted=Zlength students;omega
    · intro k hk;exact H14 k (by omega)
    · intro k hk;exact H15 k (by omega)
    · exact le_refl (1:Nat)
    · change 1≤Zlength students+1;omega
    · change (0:Int)≤0;omega
    · change 0≤Zlength students*10000;omega
    · rw[←H3];exact H18
    · change CompetitionAnswerPrefix totals (Zlength students) 0 0
      rw[←H3];exact ha
    · intro k hk
      rw[←H3] at hk ⊢
      exact H19 k hk
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11, hPure12⟩
  Exists sorted raw_sorted totals
  entailer!

private noncomputable def canonical_solver_entail_wit_6_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (naive_C_Rules.Int64Array.full total (n + 1) totals)
  ** (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted_2 __default))) <= 10000)))) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (Znth k totals (0 : Int))) ” &&
  “ ((Znth k totals (0 : Int)) <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted_2 n totals_2) ” &&
  “ (CompetitionAnswerPrefix totals_2 n ((k + 1) - 1) (Znth k totals (0 : Int))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals_2 (0 : Int))) ∧ ((Znth p totals_2 (0 : Int)) <= (n * 10000)))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  TT && emp 
|--
  “ (CompetitionAnswerPrefix totals n ((k + 1) - 1) (Znth k totals (0 : Int))) ” &&
  “ (CompetitionOuterState students n totals) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_6_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_6_1
  left
  intro students raw a n m sorted raw_sorted totals total k answer __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have ha:=answer_step_take totals n (k-1) answer H22 (by omega) (by rw[show k-1+1=k by omega];exact H1)
  rw[show k-1+1=k by omega] at ha
  have hPure :
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (students)))) ∧
    (forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) ∧
    (forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) ∧
    ((1 <= (k + 1))) ∧
    (((k + 1) <= (((@Zlength (Int × Int)) (students)) + 1))) ∧
    (((0 : Int) <= (Znth k totals (0 : Int)))) ∧
    (((Znth k totals (0 : Int)) <= (((@Zlength (Int × Int)) (students)) * 10000))) ∧
    ((CompetitionOuterState sorted ((@Zlength (Int × Int)) (students)) totals)) ∧
    ((CompetitionAnswerPrefix totals ((@Zlength (Int × Int)) (students)) ((k + 1) - 1) (Znth k totals (0 : Int)))) ∧ True := by
    refine ⟨H11,H12,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
    · change Zlength sorted=Zlength students;omega
    · intro p hp;exact H15 p (by omega)
    · intro p hp;exact H16 p (by omega)
    · change 1≤k+1;omega
    · change k+1≤Zlength students+1;omega
    · exact (H23 k (by omega)).1
    · have hb:=H23 k (by omega)
      change Znth k totals 0≤Zlength students*10000
      omega
    · rw[←H4];exact H21
    · change CompetitionAnswerPrefix totals (Zlength students) (k+1-1) _
      rw[←H4,show k+1-1=k by omega]
      exact ha
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11⟩
  Exists sorted raw_sorted totals
  entailer!

private noncomputable def canonical_solver_entail_wit_6_2 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (naive_C_Rules.Int64Array.full total (n + 1) totals)
  ** (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted_2 __default))) <= 10000)))) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted_2 n totals_2) ” &&
  “ (CompetitionAnswerPrefix totals_2 n ((k + 1) - 1) answer) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals_2 (0 : Int))) ∧ ((Znth p totals_2 (0 : Int)) <= (n * 10000)))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted_2)
  ** (naive_C_Rules.Int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  TT && emp 
|--
  “ (CompetitionAnswerPrefix totals n ((k + 1) - 1) answer) ” &&
  “ (CompetitionOuterState students n totals) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_6_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_entail_wit_6_2
  left
  intro students raw a n m sorted raw_sorted totals total k answer __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have ha:=answer_step_keep totals n (k-1) answer H22 (by omega) (by rw[show k-1+1=k by omega];exact H1)
  rw[show k-1+1=k by omega] at ha
  have hPure :
    ((Permutation students sorted)) ∧
    ((CandidatesSorted sorted)) ∧
    ((((@Zlength (Int × Int)) (sorted)) = ((@Zlength (Int × Int)) (students)))) ∧
    (forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) ∧
    (forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) ∧
    ((1 <= (k + 1))) ∧
    (((k + 1) <= (((@Zlength (Int × Int)) (students)) + 1))) ∧
    ((CompetitionOuterState sorted ((@Zlength (Int × Int)) (students)) totals)) ∧
    ((CompetitionAnswerPrefix totals ((@Zlength (Int × Int)) (students)) ((k + 1) - 1) answer)) ∧ True := by
    refine ⟨H11,H12,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
    · change Zlength sorted=Zlength students;omega
    · intro p hp;exact H15 p (by omega)
    · intro p hp;exact H16 p (by omega)
    · change 1≤k+1;omega
    · change k+1≤Zlength students+1;omega
    · rw[←H4];exact H21
    · change CompetitionAnswerPrefix totals (Zlength students) (k+1-1) _
      rw[←H4,show k+1-1=k by omega]
      exact ha
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9⟩
  Exists sorted raw_sorted totals
  entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (k > n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (n * 10000))) (PreH20 : (CompetitionOuterState sorted n totals)) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH22 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (naive_C_Rules.IntArray.full a (2 * n) raw_sorted)
|--
  EX students_after : (List (Int × Int)), EX raw_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib.Spec  m students answer) ” &&
  “ (Permutation students students_after) ” &&
  “ (((@Zlength Int) (raw_after)) = (2 * n)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_after (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students_after __default)))) ∧ ((Znth ((2 * i) + 1) raw_after (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students_after __default)))))) ”
  &&  (naive_C_Rules.IntArray.full a (2 * n) raw_after)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (k > n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (n * 10000))) (PreH20 : (CompetitionOuterState sorted n totals)) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH22 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  TT && emp 
|--
  EX students_after : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib.Spec  m students answer) ” &&
  “ (Permutation students students_after) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students_after __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students_after __default)))))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro students raw n m sorted raw_sorted totals total k answer __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hk:k-1=n := by omega
  rw[hk] at H21
  have ho:CompetitionOuterState sorted (Zlength sorted) totals := by rw[H12];exact H20
  have hm:CompetitionAnswerPrefix totals (Zlength sorted) (Zlength sorted) answer := by rw[H12];exact H21
  have hs:=final_spec sorted H11 m (by omega) totals answer ho hm
  refine ⟨sorted,spec_permutation students sorted m answer H10 hs,H10,?_,hh.2⟩
  intro i hi
  exact H14 i (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_proof_manual
