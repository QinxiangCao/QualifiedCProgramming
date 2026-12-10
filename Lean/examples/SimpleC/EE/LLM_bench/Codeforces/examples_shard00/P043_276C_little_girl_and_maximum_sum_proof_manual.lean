import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_safety_wit_7 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  “ (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) ”
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  “ (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) ”
)

theorem proof_of_solver_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_safety_wit_7 := by
  change canonical_solver_safety_wit_7
  unfold canonical_solver_safety_wit_7
  right
  intro values queries lefts rights a n left right q diff_data diff i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have hqi:=H20 i ⟨H22,H9⟩
  have hqr:=H21 i ⟨H22,H9⟩
  have hlen:Zlength diff_data=n+1 := H24.1
  have hread:Znth (Znth i rights 0) (replace_Znth (Znth i lefts 0-1) (Znth (Znth i lefts 0-1) diff_data 0+1) diff_data) 0=Znth (Znth i rights 0) diff_data 0 :=
    Znth_replace_Znth_Diff 0 diff_data _ _ _ ⟨H1,by omega⟩ ⟨H3,by omega⟩ (by omega)
  rw[hread]
  have hb:=H25 (Znth i rights 0) ⟨H3,by omega⟩
  have hu:Znth (Znth i rights 0) diff_data 0-1≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth (Znth i rights 0) diff_data 0-1 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_21 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (naive_C_Rules.Int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
|--
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ”
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (naive_C_Rules.Int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
|--
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ”
)

theorem proof_of_solver_safety_wit_21 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_safety_wit_21 := by
  change canonical_solver_safety_wit_21
  unfold canonical_solver_safety_wit_21
  right
  intro values queries lefts rights a n left right q values_sorted frequencies frequencies_sorted tail diff i answer __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 state hh
  have ha:=H24 i ⟨H13,H1⟩
  have hb:=H25 i ⟨H13,H1⟩
  have hm0:0≤Znth i values_sorted 0*Znth i frequencies_sorted 0 := mul_nonneg (by omega) hb.1
  have hm:Znth i values_sorted 0*Znth i frequencies_sorted 0≤200000*q := mul_le_mul ha.2 hb.2 hb.1 (by omega)
  have hmax:200000*q≤40000000000 := by omega
  have hprod:i*200000*q≤8000000000000000 := by nlinarith
  have hread:Znth i (frequencies_sorted++tail) 0=Znth i frequencies_sorted 0 := ListLib.app_Znth1 0 frequencies_sorted tail i (show 0≤i ∧ i<Zlength frequencies_sorted from ⟨H13,by omega⟩)
  rw[hread]
  have hu:answer+Znth i values_sorted 0*Znth i frequencies_sorted 0≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤answer+Znth i values_sorted 0*Znth i frequencies_sorted 0 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_safety_wit_22 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (naive_C_Rules.Int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
|--
  “ (((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (naive_C_Rules.Int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
|--
  “ (((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_safety_wit_22 := by
  change canonical_solver_safety_wit_22
  unfold canonical_solver_safety_wit_22
  right
  intro values queries lefts rights a n left right q values_sorted frequencies frequencies_sorted tail diff i answer __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 state hh
  have ha:=H24 i ⟨H13,H1⟩
  have hb:=H25 i ⟨H13,H1⟩
  have hm0:0≤Znth i values_sorted 0*Znth i frequencies_sorted 0 := mul_nonneg (by omega) hb.1
  have hm:Znth i values_sorted 0*Znth i frequencies_sorted 0≤200000*q := mul_le_mul ha.2 hb.2 hb.1 (by omega)
  have hmax:200000*q≤40000000000 := by omega
  have hprod:i*200000*q≤8000000000000000 := by nlinarith
  have hread:Znth i (frequencies_sorted++tail) 0=Znth i frequencies_sorted 0 := ListLib.app_Znth1 0 frequencies_sorted tail i (show 0≤i ∧ i<Zlength frequencies_sorted from ⟨H13,by omega⟩)
  rw[hread]
  have hu:Znth i values_sorted 0*Znth i frequencies_sorted 0≤9223372036854775807 := by omega
  have hl:(-9223372036854775808)≤Znth i values_sorted 0*Znth i frequencies_sorted 0 := by omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH10 : (((@Zlength Int) (lefts)) = q)) (PreH11 : (((@Zlength Int) (rights)) = q)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  (naive_C_Rules.Int64Array.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
|--
  EX diff_data : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (DifferencePrefix queries n (0 : Int) diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full retval (n + 1) diff_data)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH10 : (((@Zlength Int) (lefts)) = q)) (PreH11 : (((@Zlength Int) (rights)) = q)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int)) <= (0 : Int)))) ” &&
  “ (DifferencePrefix queries n (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_1
  right
  intro values queries lefts rights n q retval __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have hp:DifferencePrefix queries n 0 (repeat_Z (0:Int) (n+1)) := difference_initial queries n (by omega)
  have hb:∀ k,0≤k ∧ k<n+1 → -(0:Int)≤Znth k (repeat_Z (0:Int) (n+1)) 0 ∧ Znth k (repeat_Z (0:Int) (n+1)) 0≤0 := by
    intro k hk
    unfold repeat_Z
    rw[Znth_repeat]
    omega
  exact ⟨hb,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) diff_data)
|--
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ (q <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < q) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (DifferencePrefix queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i))) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) diff_data)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH11 : (((@Zlength Int) (lefts)) = q)) (PreH12 : (((@Zlength Int) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro values queries lefts rights n q diff_data diff i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hqi:=H18 i ⟨H20,H7⟩
  have hqr:=H19 i ⟨H20,H7⟩
  have h1:Znth i rights 0≤n := by omega
  have h2:0≤Znth i rights 0 := by omega
  have h3:Znth i lefts 0-1<n := by omega
  have h4:0≤Znth i lefts 0-1 := by omega
  exact ⟨h1,h2,h3,h4,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))))
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  EX diff_data_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ (DifferencePrefix queries n (i + 1) diff_data_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k diff_data_2 (0 : Int))) ∧ ((Znth k diff_data_2 (0 : Int)) <= (i + 1)))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) diff_data_2)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))) (0 : Int)) <= (i + 1)))) ” &&
  “ (DifferencePrefix queries n (i + 1) ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro values queries lefts rights n q diff_data diff i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have hqi:=H20 i ⟨H22,H9⟩
  have hqr:=H21 i ⟨H22,H9⟩
  have hlen:Zlength diff_data=n+1 := H24.1
  have hread:Znth (Znth i rights 0) (replace_Znth (Znth i lefts 0-1) (Znth (Znth i lefts 0-1) diff_data 0+1) diff_data) 0=Znth (Znth i rights 0) diff_data 0 :=
    Znth_replace_Znth_Diff 0 diff_data _ _ _ ⟨H1,by omega⟩ ⟨H3,by omega⟩ (by omega)
  rw[hread]
  have he:=Znth_indep queries i __default (0,0) ⟨H22,by omega⟩
  have hp:=difference_update queries n i (Znth i lefts 0-1) (Znth i rights 0-1) diff_data ⟨H22,by omega⟩ ⟨H1,by omega,by omega⟩ (by rw[←he];exact hqr.1) (by rw[←he];exact hqr.2) H24
  simp only[Int.sub_add_cancel] at hp
  have hb:∀ k,0≤k ∧ k<n+1 → -(i+1)≤Znth k (replace_Znth (Znth i rights 0) (Znth (Znth i rights 0) diff_data 0-1) (replace_Znth (Znth i lefts 0-1) (Znth (Znth i lefts 0-1) diff_data 0+1) diff_data)) 0 ∧ Znth k (replace_Znth (Znth i rights 0) (Znth (Znth i rights 0) diff_data 0-1) (replace_Znth (Znth i lefts 0-1) (Znth (Znth i lefts 0-1) diff_data 0+1) diff_data)) 0≤i+1 := by
    intro k hk
    rw[hp.2.2 k ⟨hk.1,by omega⟩]
    exact difference_bounds queries (i+1) k (by omega)
  exact ⟨hb,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) diff_data)
|--
  EX diff_data_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (CoveragePrefixState queries n 1 diff_data_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data_2 (0 : Int))) ∧ ((Znth k diff_data_2 (0 : Int)) <= q))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) diff_data_2)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q))) ” &&
  “ (CoveragePrefixState queries n 1 diff_data) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro values queries lefts rights n q diff_data diff i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hq:∀ j,0≤j ∧ j<Zlength queries → (0≤(Znth j queries (0,0)).1 ∧ (Znth j queries (0,0)).1≤(Znth j queries (0,0)).2) ∧ (Znth j queries (0,0)).2<n := by
    intro j hj
    rw[←Znth_indep queries j __default (0,0) hj]
    exact H12 j ⟨hj.1,by omega⟩
  have he:i=q := by omega
  have hp:=coverage_initial queries n diff_data H7 (by intro j hj;exact (hq j hj).1) (by rw[←H4,←he];exact H16)
  exact ⟨by simpa only[he] using H17,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
|--
  EX diff_data_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (CoveragePrefixState queries n (i + 1) diff_data_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data_2 (0 : Int))) ∧ ((Znth k diff_data_2 (0 : Int)) <= q))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) diff_data_2)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)) (0 : Int)) <= q))) ” &&
  “ (CoveragePrefixState queries n (i + 1) ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro values queries lefts rights n q diff_data diff i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hq:∀ j,0≤j ∧ j<Zlength queries → (0≤(Znth j queries (0,0)).1 ∧ (Znth j queries (0,0)).1≤(Znth j queries (0,0)).2) ∧ (Znth j queries (0,0)).2<n := by
    intro j hj
    rw[←Znth_indep queries j __default (0,0) hj]
    exact H12 j ⟨hj.1,by omega⟩
  have hp:=coverage_update queries n i diff_data H1 (by intro j hj;exact (hq j hj).1.2) H16
  have hb:=coverage_state_bounds queries n (i+1) _ hp
  rw[←H4] at hb
  exact ⟨hb,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) diff_data)
|--
  EX frequencies : (List Int), EX tail : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff n frequencies)
  ** (naive_C_Rules.Int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) diff_data)
|--
  EX frequencies : (List Int), EX tail : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q))) ”
  &&  (naive_C_Rules.Int64Array.full diff n frequencies)
  ** (naive_C_Rules.Int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro values queries lefts rights n q diff_data diff i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have he:i=n := by omega
  have hp:=coverage_complete queries n diff_data (he ▸ H16)
  have hb:=profile_bounds queries n _ hp
  rw[←H4] at hb
  have hl:Zlength (sublist n (n+1) diff_data)=1 := by
    have hh:Zlength diff_data=n+1 := H16.1
    have ht:=ListLib.Zlength_sublist n (n+1) diff_data ⟨by omega,by omega⟩ (show n+1≤Zlength diff_data by omega)
    change Zlength (sublist n (n+1) diff_data)=n+1-n at ht
    omega
  have hf:=naive_C_Rules.Int64Array.full_split_to_full diff n (n+1) diff_data ⟨by omega,by omega⟩
  simp only[show n+1-n=1 by omega] at hf
  sep_apply hf
  Exists (sublist 0 n diff_data) (sublist n (n+1) diff_data)
  have hn:=hp.1
  entailer!

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (frequencies)) = n)) (PreH16 : (((@Zlength Int) (tail)) = 1)) (PreH17 : (CoverageProfile queries n frequencies)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  (naive_C_Rules.Int64Array.full a n sorted)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff n frequencies)
  ** (naive_C_Rules.Int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
|--
  EX values_sorted : (List Int), EX frequencies_2 : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (values_sorted)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted) ” &&
  “ (increasing values_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000))) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_2 (0 : Int))) ∧ ((Znth k frequencies_2 (0 : Int)) <= q))) ”
  &&  (naive_C_Rules.Int64Array.full a n values_sorted)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff n frequencies_2)
  ** (naive_C_Rules.Int64Array.full (diff + (n * sizeof(INT64))) 1 tail_2)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (frequencies)) = n)) (PreH16 : (((@Zlength Int) (tail)) = 1)) (PreH17 : (CoverageProfile queries n frequencies)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 200000))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro values queries lefts rights n q frequencies tail diff sorted __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have hb:=perm_bounds values sorted 1 200000 H1 (by rw[←H5];exact H13)
  rw[H3] at hb
  exact ⟨hb,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (contents : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation contents sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (contents)) = n)) (PreH17 : (((@Zlength Int) (tail)) = 1)) (PreH18 : (Permutation values values_sorted)) (PreH19 : (increasing values_sorted)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH21 : (CoverageProfile queries n contents)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k contents (0 : Int))) ∧ ((Znth k contents (0 : Int)) <= q)))) ,
  (naive_C_Rules.Int64Array.full diff n sorted)
  ** (naive_C_Rules.Int64Array.full a n values_sorted)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
|--
  EX values_sorted_2 : (List Int), EX frequencies_2 : (List Int), EX frequencies_sorted : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (values_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted_2) ” &&
  “ (increasing values_sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted_2 (0 : Int))) ∧ ((Znth k values_sorted_2 (0 : Int)) <= 200000))) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ (Permutation frequencies_2 frequencies_sorted) ” &&
  “ (increasing frequencies_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q))) ”
  &&  (naive_C_Rules.Int64Array.full a n values_sorted_2)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted ++ tail_2))
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (contents : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation contents sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (contents)) = n)) (PreH17 : (((@Zlength Int) (tail)) = 1)) (PreH18 : (Permutation values values_sorted)) (PreH19 : (increasing values_sorted)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH21 : (CoverageProfile queries n contents)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k contents (0 : Int))) ∧ ((Znth k contents (0 : Int)) <= q)))) ,
  (naive_C_Rules.Int64Array.full diff n sorted)
  ** (naive_C_Rules.Int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
|--
  EX frequencies_2 : (List Int), EX frequencies_sorted : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (values_sorted)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted) ” &&
  “ (increasing values_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000))) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ (Permutation frequencies_2 frequencies_sorted) ” &&
  “ (increasing frequencies_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q))) ”
  &&  (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted ++ tail_2))
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro values queries lefts rights n q values_sorted contents tail diff sorted __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hb:=perm_bounds contents sorted 0 q H1 (by rw[H16];exact H22)
  rw[H3] at hb
  have hf:=naive_C_Rules.Int64Array.full_merge_to_full diff n (n+1) sorted tail ⟨by omega,by omega⟩
  simp only[show n+1-n=1 by omega] at hf
  change (naive_C_Rules.Int64Array.full diff n sorted ** naive_C_Rules.Int64Array.full (diff+n*sizeof(INT64)) 1 tail) |-- naive_C_Rules.Int64Array.full diff (n+1) (sorted++tail) at hf
  sep_apply hf
  Exists contents sorted tail
  entailer!

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  (naive_C_Rules.Int64Array.full a n values_sorted)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
|--
  EX values_sorted_2 : (List Int), EX frequencies_2 : (List Int), EX frequencies_sorted_2 : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (values_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted_2) ” &&
  “ (increasing values_sorted_2) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ (Permutation frequencies_2 frequencies_sorted_2) ” &&
  “ (increasing frequencies_sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted_2 (0 : Int))) ∧ ((Znth k values_sorted_2 (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted_2 (0 : Int))) ∧ ((Znth k frequencies_sorted_2 (0 : Int)) <= q))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((0 : Int) * 200000) * q)) ” &&
  “ (DotProductPrefix values_sorted_2 frequencies_sorted_2 (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full a n values_sorted_2)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted_2 ++ tail_2))
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  TT && emp 
|--
  “ (DotProductPrefix values_sorted frequencies_sorted (0 : Int) (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= ((@Zlength (Int × Int)) (queries))))) ” &&
  “ (Permutation values frequencies_sorted) ” &&
  “ (CoverageProfile queries n values) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_9
  left
  intro values queries lefts rights a n left right q values_sorted frequencies frequencies_sorted tail diff __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hp:=dot_initial values_sorted frequencies_sorted (by omega)
  Exists values_sorted frequencies frequencies_sorted tail
  entailer!

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (naive_C_Rules.Int64Array.full a n values_sorted)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
|--
  EX values_sorted_2 : (List Int), EX frequencies_2 : (List Int), EX frequencies_sorted_2 : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (values_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted_2) ” &&
  “ (increasing values_sorted_2) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ (Permutation frequencies_2 frequencies_sorted_2) ” &&
  “ (increasing frequencies_sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted_2 (0 : Int))) ∧ ((Znth k values_sorted_2 (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted_2 (0 : Int))) ∧ ((Znth k frequencies_sorted_2 (0 : Int)) <= q))) ” &&
  “ ((0 : Int) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ” &&
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= (((i + 1) * 200000) * q)) ” &&
  “ (DotProductPrefix values_sorted_2 frequencies_sorted_2 (i + 1) (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ”
  &&  (naive_C_Rules.Int64Array.full a n values_sorted_2)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
  ** (naive_C_Rules.Int64Array.full diff (n + 1) (frequencies_sorted_2 ++ tail_2))
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  TT && emp 
|--
  “ (DotProductPrefix values_sorted frequencies_sorted (i + 1) (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ” &&
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= (((i + 1) * 200000) * q)) ” &&
  “ ((0 : Int) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= ((@Zlength (Int × Int)) (queries))))) ” &&
  “ (Permutation values frequencies_sorted) ” &&
  “ (CoverageProfile queries n values) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_entail_wit_10
  left
  intro values queries lefts rights a n left right q values_sorted frequencies frequencies_sorted tail diff i answer __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  have ha:=H24 i ⟨H13,H1⟩
  have hb:=H25 i ⟨H13,H1⟩
  have hm0:0≤Znth i values_sorted 0*Znth i frequencies_sorted 0 := mul_nonneg (by omega) hb.1
  have hm:Znth i values_sorted 0*Znth i frequencies_sorted 0≤200000*q := mul_le_mul ha.2 hb.2 hb.1 (by omega)
  have hmax:200000*q≤40000000000 := by omega
  have hprod:i*200000*q≤8000000000000000 := by nlinarith
  have hread:Znth i (frequencies_sorted++tail) 0=Znth i frequencies_sorted 0 := ListLib.app_Znth1 0 frequencies_sorted tail i (show 0≤i ∧ i<Zlength frequencies_sorted from ⟨H13,by omega⟩)
  rw[hread]
  have hp:=dot_step values_sorted frequencies_sorted i answer (by omega) H28
  have hu:answer+Znth i values_sorted 0*Znth i frequencies_sorted 0≤(i+1)*200000*q := by nlinarith
  have hl:0≤answer+Znth i values_sorted 0*Znth i frequencies_sorted 0 := by omega
  Exists values_sorted frequencies frequencies_sorted tail
  entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (naive_C_Rules.Int64Array.full a n values_sorted)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
|--
  EX values_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib.Spec  values queries answer) ” &&
  “ (Permutation values values_after) ”
  &&  (naive_C_Rules.Int64Array.full a n values_after)
  ** (naive_C_Rules.IntArray.full left q lefts)
  ** (naive_C_Rules.IntArray.full right q rights)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib.Spec  values queries answer) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro values queries lefts rights n q values_sorted frequencies frequencies_sorted tail diff i answer __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 state hh
  have hq:∀ j,0≤j ∧ j<Zlength queries → (0≤(Znth j queries (0,0)).1 ∧ (Znth j queries (0,0)).1≤(Znth j queries (0,0)).2) ∧ (Znth j queries (0,0)).2<n := by
    intro j hj
    rw[←Znth_indep queries j __default (0,0) hj]
    exact H12 j ⟨hj.1,by omega⟩
  have he:i=Zlength values_sorted := by omega
  have hd:=dot_complete values_sorted frequencies_sorted answer (he ▸ H28)
  have hp:=sorted_spec values values_sorted frequencies frequencies_sorted queries H19 H22 H20 H23 (by rw[←H3];exact H21) (by rw[←H3];exact hq)
  rw[←hd] at hp
  exact ⟨hp,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_proof_manual
