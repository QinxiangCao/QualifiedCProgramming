import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 (s - 1)) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 (s - 1))) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((s - 1) <= 31) ” &&
  “ ((0 : Int) <= (s - 1)) ”
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 (s - 1)) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 (s - 1))) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((s - 1) <= 31) ” &&
  “ ((0 : Int) <= (s - 1)) ”
)

theorem proof_of_solver_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_safety_wit_10 := by
  change canonical_solver_safety_wit_10
  unfold canonical_solver_safety_wit_10
  right
  intro a b c need_a need_b need_c fam best s cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hb := small_power (s-1) ⟨by omega,by omega⟩
  have hu : Z.shiftl 1 (s-1) ≤ 2147483647 := by omega
  have hl : -2147483648 ≤ Z.shiftl 1 (s-1) := by omega
  exact ⟨hu, hl, (show (0 : Int) ≤ 1 by decide), (show s-1 ≤ 31 by omega), (show 0 ≤ s-1 by omega)⟩

private noncomputable def canonical_solver_safety_wit_18 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 d) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 d)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (d <= 31) ” &&
  “ ((0 : Int) <= d) ”
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  “ ((Z.shiftl 1 d) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 d)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (d <= 31) ” &&
  “ ((0 : Int) <= d) ”
)

theorem proof_of_solver_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_safety_wit_18 := by
  change canonical_solver_safety_wit_18
  unfold canonical_solver_safety_wit_18
  right
  intro a b c need_a need_b need_c fam best s cnt d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have hb := small_power d ⟨by omega,by omega⟩
  have hu : Z.shiftl 1 d ≤ 2147483647 := by omega
  have hl : -2147483648 ≤ Z.shiftl 1 d := by omega
  exact ⟨hu, hl, (show (0 : Int) ≤ 1 by decide), (show d ≤ 31 by omega), (show 0 ≤ d by omega)⟩

private noncomputable def canonical_solver_safety_wit_20 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ”
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "fam" ) )) # Int |-> (fam))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_20 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_safety_wit_20 := by
  change canonical_solver_safety_wit_20
  unfold canonical_solver_safety_wit_20
  right
  intro a b c need_a need_b need_c fam best s cnt d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 state hh
  have hv:0≤Znth d [need_a,need_b,need_c] 0 ∧ Znth d [need_a,need_b,need_c] 0≤4 := by
    have he:d=0 ∨ d=1 ∨ d=2 := by omega
    rcases he with rfl|rfl|rfl
    · change 0≤need_a ∧ need_a≤4;exact ⟨H19,H20⟩
    · change 0≤need_b ∧ need_b≤4;exact ⟨H21,H22⟩
    · change 0≤need_c ∧ need_c≤4;exact ⟨H23,H24⟩
  have hu:Znth d [need_a,need_b,need_c] 0+1≤INT_MAX := by change _≤2147483647;omega
  have hl:INT_MIN≤Znth d [need_a,need_b,need_c] 0+1 := by change -2147483648≤_;omega
  exact ⟨hu,hl⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 128) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (0 : Int) (0 : Int)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a <= 10)) (PreH3 : ((0 : Int) <= b)) (PreH4 : (b <= 10)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 10)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro a b c H1 H2 H3 H4 H5 H6 state hh
  exact ⟨best_initial a b c,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 ((@repeat_Z Int) ((0 : Int)) (3)))
|--
  EX need_a : Int, EX need_b : Int, EX need_c : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 8) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 7) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (FamilyPrefixByBits fam 1 (0 : Int) need_a need_b need_c) ”
  &&  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam < 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  TT && emp 
|--
  EX need_a : Int, EX need_b : Int, EX need_c : Int,
  “ (((@repeat_Z Int) ((0 : Int)) (3)) = (need_a :: (need_b :: (need_c :: (@List.nil Int))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 8) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 7) ” &&
  “ ((0 : Int) <= need_a) ” &&
  “ (need_a <= 4) ” &&
  “ ((0 : Int) <= need_b) ” &&
  “ (need_b <= 4) ” &&
  “ ((0 : Int) <= need_c) ” &&
  “ (need_c <= 4) ” &&
  “ (FamilyPrefixByBits fam 1 (0 : Int) need_a need_b need_c) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro a b c fam best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hp:=family_initial fam
  Exists (0:Int) (0:Int) (0:Int)
  entailer!

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 7) ” &&
  “ (1 <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= 7) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s (0 : Int) (cnt + 1) need_a_2 need_b_2 need_c_2) ”
  &&  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (SelectedDishPrefixByBits fam s (0 : Int) (cnt + 1) need_a need_b need_c) ” &&
  “ ((cnt + 1) <= 7) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro a b c need_a need_b need_c fam best s cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have hs:SelectedByMask fam s := (land_bit fam (s-1) (by omega)).mp H24
  have hp:=family_enter fam s cnt need_a need_b need_c H13 hs H23
  have hb:=dish_bounds fam s 0 (cnt+1) need_a need_b need_c ⟨H13,H1⟩ hp
  have hcnt:cnt+1≤7 := hb.1.2
  entailer!

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 ((@replace_Znth Int) (d) (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 7) ” &&
  “ (1 <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 3) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s (d + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) ≠ (0 : Int))) ,
  TT && emp 
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ (((@replace_Znth Int) (d) (((Znth d (need_a :: (need_b :: (need_c :: (@List.nil Int)))) (0 : Int)) + 1)) ((need_a :: (need_b :: (need_c :: (@List.nil Int)))))) = (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int))))) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 3) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s (d + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_4_1 := by
  change canonical_solver_entail_wit_4_1
  unfold canonical_solver_entail_wit_4_1
  right
  intro a b c need_a need_b need_c fam best s cnt d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  have hbit:Z.testbit s d=true := (land_bit s d (by omega)).mp H26
  have hp:=dish_step fam s d cnt need_a need_b need_c H13 H25
  have he:d=0 ∨ d=1 ∨ d=2 := by omega
  rcases he with rfl|rfl|rfl
  · simp only[UsesAByBits,UsesBByBits,UsesCByBits,hbit,show (0:Int)≠1 by decide,show (0:Int)≠2 by decide,show (false:Bool)≠true by decide,eq_self,true_and,false_and,and_true,and_false,if_true,if_false,Int.add_zero] at hp
    have hb:=dish_bounds fam s (0+1) cnt (need_a+1) need_b need_c ⟨H13,H14⟩ hp
    rcases hb with ⟨hcnt,ha,hb,hc⟩
    Exists (need_a+1) need_b need_c
    entailer!
  · simp only[UsesAByBits,UsesBByBits,UsesCByBits,hbit,show (1:Int)≠0 by decide,show (1:Int)≠2 by decide,show (false:Bool)≠true by decide,eq_self,true_and,false_and,and_true,and_false,if_true,if_false,Int.add_zero] at hp
    have hb:=dish_bounds fam s (1+1) cnt need_a (need_b+1) need_c ⟨H13,H14⟩ hp
    rcases hb with ⟨hcnt,ha,hb,hc⟩
    Exists need_a (need_b+1) need_c
    entailer!
  · simp only[UsesAByBits,UsesBByBits,UsesCByBits,hbit,show (2:Int)≠0 by decide,show (2:Int)≠1 by decide,show (false:Bool)≠true by decide,eq_self,true_and,false_and,and_true,and_false,if_true,if_false,Int.add_zero] at hp
    have hb:=dish_bounds fam s (2+1) cnt need_a need_b (need_c+1) ⟨H13,H14⟩ hp
    rcases hb with ⟨hcnt,ha,hb,hc⟩
    Exists need_a need_b (need_c+1)
    entailer!

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= s) ” &&
  “ (s <= 7) ” &&
  “ (1 <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= (d + 1)) ” &&
  “ ((d + 1) <= 3) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (SelectedDishPrefixByBits fam s (d + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d < 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) (PreH26 : ((Z.land s (Z.shiftl 1 d)) = (0 : Int))) ,
  TT && emp 
|--
  “ (SelectedDishPrefixByBits fam s (d + 1) cnt need_a need_b need_c) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_4_2 := by
  change canonical_solver_entail_wit_4_2
  unfold canonical_solver_entail_wit_4_2
  right
  intro a b c need_a need_b need_c fam best s cnt d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  have hbit:¬Z.testbit s d=true := by intro h;exact ((land_bit s d (by omega)).mpr h) H26
  have hp:=dish_step fam s d cnt need_a need_b need_c H13 H25
  have he:d=0 ∨ d=1 ∨ d=2 := by omega
  rcases he with rfl|rfl|rfl
  · simp only[UsesAByBits,UsesBByBits,UsesCByBits,hbit,show (0:Int)≠1 by decide,show (0:Int)≠2 by decide,show (false:Bool)≠true by decide,eq_self,true_and,false_and,and_true,and_false,if_true,if_false,Int.add_zero] at hp
    simp only [Bool.false_eq_true, if_false, Int.add_zero] at hp
    have hb:=dish_bounds fam s (0+1) cnt need_a need_b need_c ⟨H13,H14⟩ hp
    rcases hb with ⟨hcnt,ha,hb,hc⟩
    entailer!
  · simp only[UsesAByBits,UsesBByBits,UsesCByBits,hbit,show (1:Int)≠0 by decide,show (1:Int)≠2 by decide,show (false:Bool)≠true by decide,eq_self,true_and,false_and,and_true,and_false,if_true,if_false,Int.add_zero] at hp
    simp only [Bool.false_eq_true, if_false, Int.add_zero] at hp
    have hb:=dish_bounds fam s (1+1) cnt need_a need_b need_c ⟨H13,H14⟩ hp
    rcases hb with ⟨hcnt,ha,hb,hc⟩
    entailer!
  · simp only[UsesAByBits,UsesBByBits,UsesCByBits,hbit,show (2:Int)≠0 by decide,show (2:Int)≠1 by decide,show (false:Bool)≠true by decide,eq_self,true_and,false_and,and_true,and_false,if_true,if_false,Int.add_zero] at hp
    simp only [Bool.false_eq_true, if_false, Int.add_zero] at hp
    have hb:=dish_bounds fam s (2+1) cnt need_a need_b need_c ⟨H13,H14⟩ hp
    rcases hb with ⟨hcnt,ha,hb,hc⟩
    entailer!

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d >= 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= (s + 1)) ” &&
  “ ((s + 1) <= 8) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (FamilyPrefixByBits fam (s + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) (d : Int) ,
forall (PreH1 : (d >= 3)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 7)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= d)) (PreH18 : (d <= 3)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (SelectedDishPrefixByBits fam s d cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (FamilyPrefixByBits fam (s + 1) cnt need_a need_b need_c) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  right
  intro a b c need_a need_b need_c fam best s cnt d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  have he:d=3 := by omega
  have hp:=dish_finish fam s cnt need_a need_b need_c (he ▸ H25)
  entailer!

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a :: (need_b :: (need_c :: (@List.nil Int)))))
|--
  EX need_a_2 : Int, EX need_b_2 : Int, EX need_c_2 : Int,
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= fam) ” &&
  “ (fam < 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c fam best) ” &&
  “ (1 <= (s + 1)) ” &&
  “ ((s + 1) <= 8) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ ((0 : Int) <= need_a_2) ” &&
  “ (need_a_2 <= 4) ” &&
  “ ((0 : Int) <= need_b_2) ” &&
  “ (need_b_2 <= 4) ” &&
  “ ((0 : Int) <= need_c_2) ” &&
  “ (need_c_2 <= 4) ” &&
  “ (FamilyPrefixByBits fam (s + 1) cnt need_a_2 need_b_2 need_c_2) ”
  &&  (naive_C_Rules.IntArray.full ( &( "need" ) ) 3 (need_a_2 :: (need_b_2 :: (need_c_2 :: (@List.nil Int)))))
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (s <= 7)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam < 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) (PreH13 : (1 <= s)) (PreH14 : (s <= 8)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= 7)) (PreH17 : ((0 : Int) <= need_a)) (PreH18 : (need_a <= 4)) (PreH19 : ((0 : Int) <= need_b)) (PreH20 : (need_b <= 4)) (PreH21 : ((0 : Int) <= need_c)) (PreH22 : (need_c <= 4)) (PreH23 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) (PreH24 : ((Z.land fam (Z.shiftl 1 (s - 1))) = (0 : Int))) ,
  TT && emp 
|--
  “ (FamilyPrefixByBits fam (s + 1) cnt need_a need_b need_c) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  right
  intro a b c need_a need_b need_c fam best s cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have hs:¬SelectedByMask fam s := by intro h;exact ((land_bit fam (s-1) (by omega)).mpr h) H24
  have hp:=family_skip fam s cnt need_a need_b need_c H13 hs H23
  entailer!

private noncomputable def canonical_solver_entail_wit_6_1 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt > best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) cnt) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt > best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) cnt) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_6_1 := by
  change canonical_solver_entail_wit_6_1
  unfold canonical_solver_entail_wit_6_1
  right
  intro a b c v v_2 v_3 fam best s cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 state hh
  have he:s=8 := by omega
  have hf:FamilyPrefixByBits fam 8 cnt v v_2 v_3 := he ▸ H27
  have hp:=best_take a b c fam best cnt v v_2 v_3 H12 H16 hf ⟨H4,H3,H2⟩ (by omega)
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6_2 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_c > c)) (PreH2 : (need_b <= b)) (PreH3 : (need_a <= a)) (PreH4 : (s > 7)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 10)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 10)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 10)) (PreH11 : ((0 : Int) <= fam)) (PreH12 : (fam < 128)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7)) (PreH15 : (BestBeforeMaskByBits a b c fam best)) (PreH16 : (1 <= s)) (PreH17 : (s <= 8)) (PreH18 : ((0 : Int) <= cnt)) (PreH19 : (cnt <= 7)) (PreH20 : ((0 : Int) <= need_a)) (PreH21 : (need_a <= 4)) (PreH22 : ((0 : Int) <= need_b)) (PreH23 : (need_b <= 4)) (PreH24 : ((0 : Int) <= need_c)) (PreH25 : (need_c <= 4)) (PreH26 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_c > c)) (PreH2 : (need_b <= b)) (PreH3 : (need_a <= a)) (PreH4 : (s > 7)) (PreH5 : ((0 : Int) <= a)) (PreH6 : (a <= 10)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 10)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c <= 10)) (PreH11 : ((0 : Int) <= fam)) (PreH12 : (fam < 128)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7)) (PreH15 : (BestBeforeMaskByBits a b c fam best)) (PreH16 : (1 <= s)) (PreH17 : (s <= 8)) (PreH18 : ((0 : Int) <= cnt)) (PreH19 : (cnt <= 7)) (PreH20 : ((0 : Int) <= need_a)) (PreH21 : (need_a <= 4)) (PreH22 : ((0 : Int) <= need_b)) (PreH23 : (need_b <= 4)) (PreH24 : ((0 : Int) <= need_c)) (PreH25 : (need_c <= 4)) (PreH26 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_6_2 := by
  change canonical_solver_entail_wit_6_2
  unfold canonical_solver_entail_wit_6_2
  right
  intro a b c v v_2 v_3 fam best s cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 state hh
  have he:s=8 := by omega
  have hf:FamilyPrefixByBits fam 8 cnt v v_2 v_3 := he ▸ H26
  have hp:=best_keep a b c fam best cnt v v_2 v_3 H11 H15 hf (by left;intro h;omega)
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6_3 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a > a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_a > a)) (PreH2 : (s > 7)) (PreH3 : ((0 : Int) <= a)) (PreH4 : (a <= 10)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 10)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 10)) (PreH9 : ((0 : Int) <= fam)) (PreH10 : (fam < 128)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= 7)) (PreH13 : (BestBeforeMaskByBits a b c fam best)) (PreH14 : (1 <= s)) (PreH15 : (s <= 8)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt <= 7)) (PreH18 : ((0 : Int) <= need_a)) (PreH19 : (need_a <= 4)) (PreH20 : ((0 : Int) <= need_b)) (PreH21 : (need_b <= 4)) (PreH22 : ((0 : Int) <= need_c)) (PreH23 : (need_c <= 4)) (PreH24 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_6_3 := by
  change canonical_solver_entail_wit_6_3
  unfold canonical_solver_entail_wit_6_3
  right
  intro a b c v need_b need_c fam best s cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 state hh
  have he:s=8 := by omega
  have hf:FamilyPrefixByBits fam 8 cnt v need_b need_c := he ▸ H24
  have hp:=best_keep a b c fam best cnt v need_b need_c H9 H13 hf (by left;intro h;omega)
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6_4 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b > b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (need_b > b)) (PreH2 : (need_a <= a)) (PreH3 : (s > 7)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a <= 10)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 10)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 10)) (PreH10 : ((0 : Int) <= fam)) (PreH11 : (fam < 128)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 7)) (PreH14 : (BestBeforeMaskByBits a b c fam best)) (PreH15 : (1 <= s)) (PreH16 : (s <= 8)) (PreH17 : ((0 : Int) <= cnt)) (PreH18 : (cnt <= 7)) (PreH19 : ((0 : Int) <= need_a)) (PreH20 : (need_a <= 4)) (PreH21 : ((0 : Int) <= need_b)) (PreH22 : (need_b <= 4)) (PreH23 : ((0 : Int) <= need_c)) (PreH24 : (need_c <= 4)) (PreH25 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_6_4 := by
  change canonical_solver_entail_wit_6_4
  unfold canonical_solver_entail_wit_6_4
  right
  intro a b c v v_2 need_c fam best s cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have he:s=8 := by omega
  have hf:FamilyPrefixByBits fam 8 cnt v v_2 need_c := he ▸ H25
  have hp:=best_keep a b c fam best cnt v v_2 need_c H10 H14 hf (by left;intro h;omega)
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6_5 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 10) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 10) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 10) ” &&
  “ ((0 : Int) <= (fam + 1)) ” &&
  “ ((fam + 1) <= 128) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7) ” &&
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (need_a : Int) (need_b : Int) (need_c : Int) (fam : Int) (best : Int) (s : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= best)) (PreH2 : (need_c <= c)) (PreH3 : (need_b <= b)) (PreH4 : (need_a <= a)) (PreH5 : (s > 7)) (PreH6 : ((0 : Int) <= a)) (PreH7 : (a <= 10)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 10)) (PreH10 : ((0 : Int) <= c)) (PreH11 : (c <= 10)) (PreH12 : ((0 : Int) <= fam)) (PreH13 : (fam < 128)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 7)) (PreH16 : (BestBeforeMaskByBits a b c fam best)) (PreH17 : (1 <= s)) (PreH18 : (s <= 8)) (PreH19 : ((0 : Int) <= cnt)) (PreH20 : (cnt <= 7)) (PreH21 : ((0 : Int) <= need_a)) (PreH22 : (need_a <= 4)) (PreH23 : ((0 : Int) <= need_b)) (PreH24 : (need_b <= 4)) (PreH25 : ((0 : Int) <= need_c)) (PreH26 : (need_c <= 4)) (PreH27 : (FamilyPrefixByBits fam s cnt need_a need_b need_c)) ,
  TT && emp 
|--
  “ (BestBeforeMaskByBits a b c (fam + 1) best) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_entail_wit_6_5 := by
  change canonical_solver_entail_wit_6_5
  unfold canonical_solver_entail_wit_6_5
  right
  intro a b c v v_2 v_3 fam best s cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 state hh
  have he:s=8 := by omega
  have hf:FamilyPrefixByBits fam 8 cnt v v_2 v_3 := he ▸ H27
  have hp:=best_keep a b c fam best cnt v v_2 v_3 H12 H16 hf (by exact Or.inr H1)
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam >= 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib.Spec  a b c best) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (fam : Int) (best : Int) ,
forall (PreH1 : (fam >= 128)) (PreH2 : ((0 : Int) <= a)) (PreH3 : (a <= 10)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 10)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 10)) (PreH8 : ((0 : Int) <= fam)) (PreH9 : (fam <= 128)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7)) (PreH12 : (BestBeforeMaskByBits a b c fam best)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib.Spec  a b c best) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro a b c fam best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have he:fam=128 := by omega
  exact ⟨best_spec a b c best H2 H4 H6 (he ▸ H12),hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_proof_manual
