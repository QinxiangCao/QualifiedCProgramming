import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem read_char (xs : List Int) (i : Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (xs++[0]) 0=Znth i xs 48 := by
  have h : Znth i (xs++[0]) 0=Znth i xs 0 := ListLib.app_Znth1 0 xs [0] i hi
  exact h.trans (Znth_indep xs i 0 48 hi)

private noncomputable def canonical_solver_safety_wit_17 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) > k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (naive_C_Rules.IntArray.full next n next_values)
  ** (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ (((Znth i next_values (0 : Int)) - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i next_values (0 : Int)) - i)) ”
) ∨
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) > k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (naive_C_Rules.IntArray.full next n next_values)
  ** (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ (((Znth i next_values (0 : Int)) - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i next_values (0 : Int)) - i)) ”
)

theorem proof_of_solver_safety_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_safety_wit_17 := by
  change canonical_solver_safety_wit_17
  unfold canonical_solver_safety_wit_17
  right
  intro seats s n k next_values i answer last nearest next H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hn:=H20.2 i (by rw[H20.1];omega)
  simp only[Int.zero_add] at hn
  have hb:=nearest_bounds seats k i _ (by omega) hn
  have h : Znth i next_values 0-i≤2147483647 ∧ -2147483648≤Znth i next_values 0-i := by omega
  exact h

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (seats)))) (PreH5 : (((@Zlength Int) (seats)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) ,
  (naive_C_Rules.IntArray.undef_full retval n)
  ** (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX suffix : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((-k) - 1) = ((-k) - 1)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (((n - 1) + 1) <= (n + k)) ” &&
  “ ((n + k) <= (n + k)) ” &&
  “ (RightNearest seats k ((n - 1) + 1) (n + k)) ” &&
  “ (RightNearestSuffix seats k ((n - 1) + 1) suffix) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) ((n - 1) + 1))
  ** (naive_C_Rules.IntArray.seg retval ((n - 1) + 1) n suffix)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (seats)))) (PreH5 : (((@Zlength Int) (seats)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) ,
  (naive_C_Rules.IntArray.undef_full retval n)
|--
  EX suffix : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (((n - 1) + 1) <= (n + k)) ” &&
  “ ((n + k) <= (n + k)) ” &&
  “ (RightNearest seats k ((n - 1) + 1) (n + k)) ” &&
  “ (RightNearestSuffix seats k ((n - 1) + 1) suffix) ”
  &&  (naive_C_Rules.IntArray.undef_seg retval (0 : Int) ((n - 1) + 1))
  ** (naive_C_Rules.IntArray.seg retval ((n - 1) + 1) n suffix)
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro seats n k retval H1 H2 H3 H4 H5 H6 H7
  rw[show n-1+1=n by omega]
  Exists ([] : List Int)
  rel_rw [naive_C_Rules.IntArray.seg_empty retval n n]
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval n)
  have hn:=nearest_empty seats k
  have hs:=suffix_empty seats k
  rw[←H2] at hn hs
  entailer!

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (naive_C_Rules.IntArray.undef_seg next (0 : Int) i)
  ** (((next + (i * sizeof(INT)))) # Int |-> (i))
  ** (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.seg next (i + 1) n suffix)
|--
  EX suffix_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((i - 1) + 1) <= i) ” &&
  “ (i <= (n + k)) ” &&
  “ (RightNearest seats k ((i - 1) + 1) i) ” &&
  “ (RightNearestSuffix seats k ((i - 1) + 1) suffix_2) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next (0 : Int) ((i - 1) + 1))
  ** (naive_C_Rules.IntArray.seg next ((i - 1) + 1) n suffix_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : (i >= (0 : Int))) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : (answer = (0 : Int))) (PreH12 : (last = ((-k) - 1))) (PreH13 : ((-1) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (i + 1) nearest)) (PreH18 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (((next + (i * sizeof(INT)))) # Int |-> (i))
  ** (naive_C_Rules.IntArray.seg next (i + 1) n suffix)
|--
  EX suffix_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((i - 1) + 1) <= i) ” &&
  “ (i <= (n + k)) ” &&
  “ (RightNearest seats k ((i - 1) + 1) i) ” &&
  “ (RightNearestSuffix seats k ((i - 1) + 1) suffix_2) ”
  &&  (naive_C_Rules.IntArray.seg next ((i - 1) + 1) n suffix_2)
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  right
  intro seats n k suffix answer last i nearest next H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hi : 0≤i ∧ i<Zlength seats := by omega
  have hn:=nearest_hit seats k i hi (by rw[←read_char seats i hi];exact H3)
  have hs:=suffix_cons seats suffix k i i H18 hn
  rw[show i-1+1=i by omega]
  Exists (i::suffix)
  rel_rw [naive_C_Rules.IntArray.seg_unfold next i n suffix i]
  entailer!

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (naive_C_Rules.IntArray.undef_seg next (0 : Int) i)
  ** (((next + (i * sizeof(INT)))) # Int |-> (nearest))
  ** (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.seg next (i + 1) n suffix)
|--
  EX suffix_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((i - 1) + 1) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k ((i - 1) + 1) nearest) ” &&
  “ (RightNearestSuffix seats k ((i - 1) + 1) suffix_2) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next (0 : Int) ((i - 1) + 1))
  ** (naive_C_Rules.IntArray.seg next ((i - 1) + 1) n suffix_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (nearest <= INT_MAX)) (PreH2 : (nearest >= INT_MIN)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i >= (0 : Int))) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : (answer = (0 : Int))) (PreH12 : (last = ((-k) - 1))) (PreH13 : ((-1) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (i + 1) nearest)) (PreH18 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (((next + (i * sizeof(INT)))) # Int |-> (nearest))
  ** (naive_C_Rules.IntArray.seg next (i + 1) n suffix)
|--
  EX suffix_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((i - 1) + 1) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k ((i - 1) + 1) nearest) ” &&
  “ (RightNearestSuffix seats k ((i - 1) + 1) suffix_2) ”
  &&  (naive_C_Rules.IntArray.seg next ((i - 1) + 1) n suffix_2)
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  right
  intro seats n k suffix answer last i nearest next H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hi : 0≤i ∧ i<Zlength seats := by omega
  have hn:=nearest_miss seats k i nearest hi (by rw[←read_char seats i hi];exact H3) H17
  have hs:=suffix_cons seats suffix k i nearest H18 hn
  rw[show i-1+1=i by omega]
  Exists (nearest::suffix)
  rel_rw [naive_C_Rules.IntArray.seg_unfold next i n suffix nearest]
  entailer!

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : (answer = (0 : Int))) (PreH9 : (last = ((-k) - 1))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= nearest)) (PreH13 : (nearest <= (n + k))) (PreH14 : (RightNearest seats k (i + 1) nearest)) (PreH15 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next (0 : Int) (i + 1))
  ** (naive_C_Rules.IntArray.seg next (i + 1) n suffix)
|--
  EX next_values : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : (answer = (0 : Int))) (PreH9 : (last = ((-k) - 1))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= nearest)) (PreH13 : (nearest <= (n + k))) (PreH14 : (RightNearest seats k (i + 1) nearest)) (PreH15 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (naive_C_Rules.IntArray.seg next (i + 1) n suffix)
|--
  EX next_values : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values) ”
  &&  (naive_C_Rules.IntArray.full next n next_values)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro seats n k suffix answer last i nearest next H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hz:i+1=0 := by omega
  rw[hz] at H14 H15 ⊢
  Exists suffix
  sep_apply (naive_C_Rules.IntArray.seg_to_full next 0 n suffix)
  simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
  entailer!

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) (PreH7 : (answer = (0 : Int))) (PreH8 : (last = ((-k) - 1))) (PreH9 : ((0 : Int) <= nearest)) (PreH10 : (nearest <= (n + k))) (PreH11 : (RightNearest seats k (0 : Int) nearest)) (PreH12 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values)
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (0 : Int)) ” &&
  “ (((-k) - 1) <= last) ” &&
  “ (last < (0 : Int)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (0 : Int) last answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) (PreH7 : (answer = (0 : Int))) (PreH8 : (last = ((-k) - 1))) (PreH9 : ((0 : Int) <= nearest)) (PreH10 : (nearest <= (n + k))) (PreH11 : (RightNearest seats k (0 : Int) nearest)) (PreH12 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (0 : Int) ((-k) - 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro seats n k next_values answer last nearest H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  exact ⟨initial seats k H6,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (naive_C_Rules.IntArray.full next n next_values)
  ** (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (answer + 1)) ” &&
  “ ((answer + 1) <= (i + 1)) ” &&
  “ (((-k) - 1) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (i + 1) i (answer + 1)) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1) i (answer + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  right
  intro seats n k next_values i answer last nearest H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hi : 0≤i ∧ i<Zlength seats := by omega
  have hv:=H9 i (by omega)
  have he:=read_char seats i hi
  have hd:=Znth_indep seats i 0 48 hi
  have hzero : Znth i seats 48=48 := by omega
  exact ⟨add seats next_values k i last answer H10 hi hzero H20 H2 H21 H1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) <= k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values)
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (((-k) - 1) <= last) ” &&
  “ (last < (i + 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (i + 1) last answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : ((i - last) <= k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1) last answer) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  right
  intro seats n k next_values i answer last nearest H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hi : 0≤i ∧ i<Zlength seats := by omega
  have hv:=H8 i (by omega)
  have he:=read_char seats i hi
  have hd:=Znth_indep seats i 0 48 hi
  have hzero : Znth i seats 48=48 := by omega
  exact ⟨skip_left seats k i last answer H9 hi hzero H19 H1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) <= k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (naive_C_Rules.IntArray.full next n next_values)
  ** (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (((-k) - 1) <= last) ” &&
  “ (last < (i + 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (i + 1) last answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) <= k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1) last answer) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_5_3 := by
  change canonical_solver_entail_wit_5_3
  unfold canonical_solver_entail_wit_5_3
  right
  intro seats n k next_values i answer last nearest H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hi : 0≤i ∧ i<Zlength seats := by omega
  have hv:=H9 i (by omega)
  have he:=read_char seats i hi
  have hd:=Znth_indep seats i 0 48 hi
  have hzero : Znth i seats 48=48 := by omega
  exact ⟨skip_right seats next_values k i last answer H10 hi hzero H20 H21 H1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1) <= last)) (PreH14 : (last < i)) (PreH15 : ((0 : Int) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (0 : Int) nearest)) (PreH18 : (PrefixPlacementState seats k i last answer)) (PreH19 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values)
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (((-k) - 1) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (i + 1) i answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1) <= last)) (PreH14 : (last < i)) (PreH15 : ((0 : Int) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (0 : Int) nearest)) (PreH18 : (PrefixPlacementState seats k i last answer)) (PreH19 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1) i answer) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_5_4 := by
  change canonical_solver_entail_wit_5_4
  unfold canonical_solver_entail_wit_5_4
  right
  intro seats n k next_values i answer last nearest H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 state hh
  have hi : 0≤i ∧ i<Zlength seats := by omega
  have ho : Znth i seats 48=49 := by rw[←read_char seats i hi];exact H1
  exact ⟨occupied_step seats k i last answer hi ho H18,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1) <= last)) (PreH13 : (last < i)) (PreH14 : ((0 : Int) <= nearest)) (PreH15 : (nearest <= (n + k))) (PreH16 : (RightNearest seats k (0 : Int) nearest)) (PreH17 : (PrefixPlacementState seats k i last answer)) (PreH18 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values)
|--
  EX next_values_2 : (List Int),
  “ (((-k) - 1) <= last) ” &&
  “ (last < n) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k n last answer) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1) <= last)) (PreH13 : (last < i)) (PreH14 : ((0 : Int) <= nearest)) (PreH15 : (nearest <= (n + k))) (PreH16 : (RightNearest seats k (0 : Int) nearest)) (PreH17 : (PrefixPlacementState seats k i last answer)) (PreH18 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer) ” &&
  “ (PrefixPlacementState seats k n last answer) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro seats n k next_values i answer last nearest H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have he:i=Zlength seats := by omega
  rw[he] at H17
  exact ⟨complete seats k last answer H17,(by rw[H2];exact H17),hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_proof_manual
