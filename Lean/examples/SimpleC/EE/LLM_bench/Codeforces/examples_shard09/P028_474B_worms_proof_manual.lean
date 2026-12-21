import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable def canonical_locate_pile_safety_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (pref : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) (pref)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes pref)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n pref (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) pref (0 : Int)) < q)) (PreH14 : (q <= (Znth hi pref (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) ”
) ∨
(
forall (pile_sizes : (List Int)) (pref : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) (pref)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes pref)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n pref (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) pref (0 : Int)) < q)) (PreH14 : (q <= (Znth hi pref (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) ”
)

theorem proof_of_locate_pile_safety_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.locate_pile_safety_wit_2 := by
  change canonical_locate_pile_safety_wit_2
  unfold canonical_locate_pile_safety_wit_2
  right
  pre_process
  have he : Z.quot (hi-lo) 2=(hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [he]
  entailer!

private noncomputable def canonical_locate_pile_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (pile_sizes : (List Int)) (pref : (List Int)) (pre : Int) (n : Int) (q : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (pile_sizes)))) (PreH4 : (((@Zlength Int) (pref)) = (n + 1))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n pref (0 : Int)))) (PreH8 : (PrefixSums pile_sizes pref)) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) (pref)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (PrefixSums pile_sizes pref) ” &&
  “ (1 <= q) ” &&
  “ (q <= (Znth n pref (0 : Int))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (n <= n) ” &&
  “ ((Znth (1 - 1) pref (0 : Int)) < q) ” &&
  “ (q <= (Znth n pref (0 : Int))) ”
  &&  (naive_C_Rules.Int64Array.full pre (n + 1) pref)
) ∨
(
forall (pile_sizes : (List Int)) (pref : (List Int)) (n : Int) (q : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (pile_sizes)))) (PreH4 : (((@Zlength Int) (pref)) = (n + 1))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n pref (0 : Int)))) (PreH8 : (PrefixSums pile_sizes pref)) ,
  TT && emp 
|--
  “ ((Znth (1 - 1) pref (0 : Int)) < q) ”
  &&  emp
)

theorem proof_of_locate_pile_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.locate_pile_entail_wit_1 := by
  change canonical_locate_pile_entail_wit_1
  unfold canonical_locate_pile_entail_wit_1
  right
  pre_process
  have he := PreH8.2 0 (by omega)
  change Znth 0 pref 0=sum_range 0 (-1) (fun k => Znth k pile_sizes 0) at he
  rw [sum_range_zero] at he
  rw [show (1:Int)-1=0 by decide,he]
  entailer!

private noncomputable def canonical_locate_pile_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (pref : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) (pref)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes pref)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n pref (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) pref (0 : Int)) < q)) (PreH14 : (q <= (Znth hi pref (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ (lo <= (lo + (Z.quot (hi - lo) 2))) ” &&
  “ ((lo + (Z.quot (hi - lo) 2)) < hi) ” &&
  “ (q <= 9223372036854775807) ” &&
  “ (q >= (-9223372036854775808)) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) (pref)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (PrefixSums pile_sizes pref) ” &&
  “ (1 <= q) ” &&
  “ (q <= (Znth n pref (0 : Int))) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ ((Znth (lo - 1) pref (0 : Int)) < q) ” &&
  “ (q <= (Znth hi pref (0 : Int))) ”
  &&  ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
) ∨
(
forall (pile_sizes : (List Int)) (pref : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (q <= 9223372036854775807)) (PreH2 : (q >= (-9223372036854775808))) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot (hi - lo) 2)) >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (n = ((@Zlength Int) (pile_sizes)))) (PreH15 : (((@Zlength Int) (pref)) = (n + 1))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH17 : (PrefixSums pile_sizes pref)) (PreH18 : (1 <= q)) (PreH19 : (q <= (Znth n pref (0 : Int)))) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : ((Znth (lo - 1) pref (0 : Int)) < q)) (PreH24 : (q <= (Znth hi pref (0 : Int)))) ,
  TT && emp 
|--
  “ ((lo + (Z.quot (hi - lo) 2)) < hi) ” &&
  “ (lo <= (lo + (Z.quot (hi - lo) 2))) ”
  &&  emp
)

theorem proof_of_locate_pile_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.locate_pile_entail_wit_2 := by
  change canonical_locate_pile_entail_wit_2
  unfold canonical_locate_pile_entail_wit_2
  right
  pre_process
  have he : Z.quot (hi-lo) 2=(hi-lo)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [he]
  entailer!

private noncomputable def canonical_locate_pile_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (pref : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot (hi - lo) 2)) pref (0 : Int)) < q)) (PreH2 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH3 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH4 : (q <= 9223372036854775807)) (PreH5 : (q >= (-9223372036854775808))) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Int) (pile_sizes)))) (PreH12 : (((@Zlength Int) (pref)) = (n + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH14 : (PrefixSums pile_sizes pref)) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n pref (0 : Int)))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1) pref (0 : Int)) < q)) (PreH21 : (q <= (Znth hi pref (0 : Int)))) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) (pref)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (PrefixSums pile_sizes pref) ” &&
  “ (1 <= q) ” &&
  “ (q <= (Znth n pref (0 : Int))) ” &&
  “ (1 <= ((lo + (Z.quot (hi - lo) 2)) + 1)) ” &&
  “ (((lo + (Z.quot (hi - lo) 2)) + 1) <= hi) ” &&
  “ (hi <= n) ” &&
  “ ((Znth (((lo + (Z.quot (hi - lo) 2)) + 1) - 1) pref (0 : Int)) < q) ” &&
  “ (q <= (Znth hi pref (0 : Int))) ”
  &&  (naive_C_Rules.Int64Array.full pre (n + 1) pref)
) ∨
(
forall (pile_sizes : (List Int)) (pref : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot (hi - lo) 2)) pref (0 : Int)) < q)) (PreH2 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH3 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH4 : (q <= 9223372036854775807)) (PreH5 : (q >= (-9223372036854775808))) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Int) (pile_sizes)))) (PreH12 : (((@Zlength Int) (pref)) = (n + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH14 : (PrefixSums pile_sizes pref)) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n pref (0 : Int)))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1) pref (0 : Int)) < q)) (PreH21 : (q <= (Znth hi pref (0 : Int)))) ,
  TT && emp 
|--
  “ ((Znth (((lo + (Z.quot (hi - lo) 2)) + 1) - 1) pref (0 : Int)) < q) ”
  &&  emp
)

theorem proof_of_locate_pile_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.locate_pile_entail_wit_3_2 := by
  change canonical_locate_pile_entail_wit_3_2
  unfold canonical_locate_pile_entail_wit_3_2
  right
  pre_process
  rw [show lo+Z.quot (hi-lo) 2+1-1=lo+Z.quot (hi-lo) 2 by omega]
  entailer!

private noncomputable def canonical_locate_pile_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (pref : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) (pref)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes pref)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n pref (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) pref (0 : Int)) < q)) (PreH14 : (q <= (Znth hi pref (0 : Int)))) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ (PileIndex pile_sizes q lo) ”
  &&  (naive_C_Rules.Int64Array.full pre (n + 1) pref)
) ∨
(
forall (pile_sizes : (List Int)) (pref : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) (pref)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes pref)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n pref (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) pref (0 : Int)) < q)) (PreH14 : (q <= (Znth hi pref (0 : Int)))) ,
  TT && emp 
|--
  “ (PileIndex pile_sizes q lo) ”
  &&  emp
)

theorem proof_of_locate_pile_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.locate_pile_return_wit_1 := by
  change canonical_locate_pile_return_wit_1
  unfold canonical_locate_pile_return_wit_1
  right
  pre_process
  have h1 := PreH7.2 (lo-1) (by omega)
  have h2 := PreH7.2 lo (by omega)
  rw [show lo-1-1=lo-2 by omega] at h1
  have hh : hi=lo := by omega
  subst hi
  have hs : PileIndex pile_sizes q lo := ⟨by omega,by omega,by omega⟩
  entailer!

private noncomputable def canonical_solver_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pref)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes pref)) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pref ++ (old_next :: (@List.nil Int))))
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) pref (0 : Int)) + (Znth i pile_sizes (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) pref (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ”
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pref)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes pref)) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) (pref ++ (old_next :: (@List.nil Int))))
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) pref (0 : Int)) + (Znth i pile_sizes (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) pref (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_safety_wit_6 := by
  change canonical_solver_safety_wit_6
  unfold canonical_solver_safety_wit_6
  right
  pre_process
  have h1 := PreH13.2 i (by omega)
  have h2 := sum_range_succ i (fun k => Znth k pile_sizes 0) (by omega)
  dsimp only at h2
  have h3 := sum_range_upper_bound pile_sizes n i PreH8 ⟨PreH10,PreH11⟩ PreH5
  simp only [Int.sub_zero]
  have hb : Znth i pref 0+Znth i pile_sizes 0≤9223372036854775807 ∧ -9223372036854775808≤Znth i pref 0+Znth i pile_sizes 0 := by omega
  entailer!

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int))) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
  ** (naive_C_Rules.Int64Array.seg_shape pre 1 (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH9 : (Pre pile_sizes worm_queries)) (PreH10 : (n = ((@Zlength Int) (pile_sizes)))) (PreH11 : (m = ((@Zlength Int) (worm_queries)))) ,
  (naive_C_Rules.IntArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
|--
  “ (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int))) ”
  &&  (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
  ** (naive_C_Rules.Int64Array.seg_shape pre 1 (n + 1))
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  pre_process
  have hs := prefix_sums_nil pile_sizes (by omega)
  sep_apply (naive_C_Rules.Int64Array.seg_single pre 0 0)
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre 0 (n+1) (by omega))
  simp only [Int.zero_add]
  entailer!

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int)))) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
  ** (naive_C_Rules.Int64Array.seg_shape pre 1 (n + 1))
|--
  EX pref : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (pref)) = ((0 : Int) + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes pref) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((0 : Int) + 1) pref)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((0 : Int) + 1) (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int)))) ,
  (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
|--
  EX pref : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (pref)) = ((0 : Int) + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes pref) ”
  &&  (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((0 : Int) + 1) pref)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  pre_process
  Exists ([0] : List Int)
  entailer!

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pref)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes pref)) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) pref)
  ** (naive_C_Rules.Int64Array.seg_shape pre (i + 1) (n + 1))
|--
  EX prefix_2 : (List Int), EX old_next : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes prefix_2) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) prefix_2)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pref)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes pref)) ,
  (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (naive_C_Rules.IntArray.full_shape out m)
|--
  (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  pre_process
  rel_rw [naive_C_Rules.Int64Array.missing_i_shape_unfold pre (i+1) (i+1) (n+1) (by omega)]
  Left
  entailer!

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pref)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes pref)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) pref (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ((pref ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  EX prefix_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (prefix_next)) = (i + 2)) ” &&
  “ (PrefixSumsPrefix pile_sizes prefix_next) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 2) prefix_next)
  ** (naive_C_Rules.Int64Array.seg_shape pre (i + 2) (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pref)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes pref)) ,
  (naive_C_Rules.Int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) pref (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ((pref ++ (old_next :: (@List.nil Int))))))
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  EX prefix_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (prefix_next)) = (i + 2)) ” &&
  “ (PrefixSumsPrefix pile_sizes prefix_next) ”
  &&  (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 2) prefix_next)
  ** (naive_C_Rules.Int64Array.seg_shape pre (i + 2) (n + 1))
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  pre_process
  have he : replace_Znth (i+1) (Znth i pref 0+Znth i pile_sizes 0) (pref++[old_next])=pref++[Znth i pref 0+Znth i pile_sizes 0] := by rw [←PreH12];exact replace_app_last _ _ _
  simp only [Int.sub_zero]
  rw [he]
  have hs := prefix_sums_extend pile_sizes pref i PreH12 (by omega) PreH13
  have hl : Zlength (pref++[Znth i pref 0+Znth i pile_sizes 0])=i+2 := by rw [Zlength_app];change Zlength pref+1=i+2;omega
  Exists (pref++[Znth i pref 0+Znth i pile_sizes 0])
  sep_apply (naive_C_Rules.Int64Array.full_to_seg pre (i+1+1) (pref++[Znth i pref 0+Znth i pile_sizes 0]))
  sep_apply (naive_C_Rules.Int64Array.missing_i_shape_to_seg_shape_head pre (i+1) (n+1) (by omega))
  rw [show i+1+1=i+2 by omega]
  entailer!

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (prefix_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (prefix_next)) = (i + 2))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next)) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 2) prefix_next)
  ** (naive_C_Rules.Int64Array.seg_shape pre (i + 2) (n + 1))
|--
  EX pref : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pref)) = ((i + 1) + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes pref) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pref)
  ** (naive_C_Rules.Int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) (prefix_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (prefix_next)) = (i + 2))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next)) ,
  (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 2) prefix_next)
|--
  EX pref : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pref)) = ((i + 1) + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes pref) ”
  &&  (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) ((i + 1) + 1) pref)
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  pre_process
  Exists prefix_next
  rw [show i+1+1=i+2 by omega]
  entailer!

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pref)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes pref)) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) pref)
  ** (naive_C_Rules.Int64Array.seg_shape pre (i + 1) (n + 1))
|--
  EX prefix_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (pref : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (pref)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes pref)) ,
  TT && emp 
|--
  “ (PrefixSums pile_sizes pref) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  pre_process
  have hs := prefix_sums_complete pile_sizes pref (by omega) PreH14
  entailer!

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes pref)) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full_shape out m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  EX prefix_2 : (List Int), EX result : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((@Zlength Int) (result)) = (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) (0 : Int) result)
  ** (naive_C_Rules.IntArray.seg_shape out (0 : Int) m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pref : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes pref)) ,
  (naive_C_Rules.IntArray.full_shape out m)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j (@List.nil Int) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.seg_shape out (0 : Int) m)
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  pre_process
  have hv : ∀ j : Int, 0≤j ∧ j<0 → PileIndex pile_sizes (Znth j worm_queries 0) (Znth j ([] : List Int) 0) := by intro j hj;omega
  sep_apply (naive_C_Rules.IntArray.full_shape_to_seg_shape out m)
  entailer!

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes pref)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) i result)
  ** (naive_C_Rules.IntArray.seg_shape out i m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  EX prefix_2 : (List Int), EX result_2 : (List Int), EX old_out : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result_2)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_2 (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) i result_2)
  ** (((out + (i * sizeof(INT)))) # Int |-> (old_out))
  ** (naive_C_Rules.IntArray.missing_i_shape out i i m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pref : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes pref)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg_shape out (i + 1) m)
|--
  (naive_C_Rules.IntArray.missing_i_shape out i i m)
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  pre_process
  rel_rw [naive_C_Rules.IntArray.missing_i_shape_unfold out i i m (by omega)]
  Left
  entailer!

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (PileIndex pile_sizes (Znth i worm_queries (0 : Int)) retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes pref)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (naive_C_Rules.IntArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((result ++ (old_out :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.IntArray.missing_i_shape out i i m)
|--
  EX prefix_2 : (List Int), EX result_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result_next)) = (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_next (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) result_next)
  ** (naive_C_Rules.IntArray.seg_shape out (i + 1) m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pref : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (PileIndex pile_sizes (Znth i worm_queries (0 : Int)) retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes pref)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (naive_C_Rules.IntArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((result ++ (old_out :: (@List.nil Int))))))
  ** (naive_C_Rules.IntArray.missing_i_shape out i i m)
|--
  EX result_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes pref) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result_next)) = (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_next (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) result_next)
  ** (naive_C_Rules.IntArray.seg_shape out (i + 1) m)
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  pre_process
  have he : replace_Znth i retval (result++[old_out])=result++[retval] := by rw [←PreH14];exact replace_app_last _ _ _
  rw [he]
  have hs := pile_index_append pile_sizes worm_queries result i retval PreH14 PreH15 PreH1
  have hl : Zlength (result++[retval])=i+1 := by rw [Zlength_app];change Zlength result+1=i+1;omega
  Exists (result++[retval])
  sep_apply (naive_C_Rules.IntArray.full_to_seg out (i+1) (result++[retval]))
  sep_apply (naive_C_Rules.IntArray.missing_i_shape_to_seg_shape_head out i m (by omega))
  entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes pref)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) i result)
  ** (naive_C_Rules.IntArray.seg_shape out i m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib.Spec  pile_sizes worm_queries result_2) ”
  &&  (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** (naive_C_Rules.IntArray.full out m result_2)
  ** (naive_C_Rules.Int64Array.full_shape pre (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (pre : Int) (pref : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes pref)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib.Spec  pile_sizes worm_queries result) ”
  &&  (naive_C_Rules.Int64Array.full_shape pre (n + 1))
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  pre_process
  have hs : Spec pile_sizes worm_queries result := ⟨by omega,fun j hj => PreH15 j (by omega)⟩
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape pre (n+1) pref)
  entailer!

private noncomputable def canonical_solver_partial_solve_wit_5_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes pref)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Int) (result)) = i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.IntArray.missing_i_shape out i i m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ ((Znth i worm_queries (0 : Int)) <= (Znth n pref (0 : Int))) ” &&
  “ (((@Zlength Int) (pref)) = (n + 1)) ”
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (pref : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH13 : (Pre pile_sizes worm_queries)) (PreH14 : (n = ((@Zlength Int) (pile_sizes)))) (PreH15 : (m = ((@Zlength Int) (worm_queries)))) (PreH16 : (PrefixSums pile_sizes pref)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < m)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.full queries m worm_queries)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full piles n pile_sizes)
  ** (naive_C_Rules.IntArray.missing_i_shape out i i m)
  ** (naive_C_Rules.Int64Array.full pre (n + 1) pref)
|--
  “ (((@Zlength Int) (pref)) = (n + 1)) ” &&
  “ ((Znth i worm_queries (0 : Int)) <= (Znth n pref (0 : Int))) ”
)

theorem proof_of_solver_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal.solver_partial_solve_wit_5_pure := by
  change canonical_solver_partial_solve_wit_5_pure
  unfold canonical_solver_partial_solve_wit_5_pure
  right
  pre_process
  have hl := PreH16.1
  have hb := query_bound_by_prefix_total pile_sizes worm_queries pref n i PreH13 PreH14 (by omega) (by omega) PreH16
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_proof_manual
