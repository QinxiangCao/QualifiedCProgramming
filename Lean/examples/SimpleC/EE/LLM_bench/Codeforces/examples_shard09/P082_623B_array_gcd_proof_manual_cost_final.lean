import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_cost_bounds
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_storage
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_factor_steps
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_auto

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option Elab.async false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]



open AUXLib CF09P082 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance cost_final_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance cost_final_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cost_final_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_cost_for_prime_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_8
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (2 <= p) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) <= 4611686018427387904) ” &&
  “ ((0 : Int) <= ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ” &&
  “ (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost))))) <= 4611686018427387904) ” &&
  “ (CostForPrimeState values a b p (i + 1) ((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost))) ((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a))) ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62))))))))) ((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ((after + cost)))))) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:=state_step (a:=values) (del:=a) (change:=b) (p:=p) (i:=i)
    ⟨by omega,by omega⟩ PreH2 ⟨PreH4,by unfold INF; omega⟩ PreH19
    (show cost=ElemCost b p (Znth i values 0) by rw [PreH16,PreH13]) PreH27
  have hb:=state_bounds PreH2 PreH4 hs
  change CostForPrimeState values a b p (i+1)
      (min (Z.shiftl 1 62) (keep+cost)) (min (Z.shiftl 1 62) (cutFresh+a))
      (min (Z.shiftl 1 62) (min (cutAfterKeep+a) (max (keep+a) ((Z.shiftl 1 62)-i*(Z.shiftl 1 62)))))
      (min (Z.shiftl 1 62) (min (min cutFresh cutAfterKeep+cost) (after+cost))) at hs
  simp only [INF] at hb
  simp only [hshift] at *
  rcases hb with ⟨⟨hb1,hb2⟩,⟨hb3,hb4⟩,⟨hb5,hb6⟩,⟨hb7,hb8⟩⟩
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_safety_wit_76 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_safety_wit_76 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_safety_wit_76
  left
  intro values arr n a b p i v cost keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "nafter" ) )) # Int64 |-> ((Z.shiftl 1 62)))
  ** ((( &( "best_prev_cut" ) )) # Int64 |-> (((min (α := Int)) (cutFresh) (cutAfterKeep))))
  ** ((( &( "cutAfterKeep" ) )) # Int64 |-> (cutAfterKeep))
  ** ((( &( "cutFresh" ) )) # Int64 |-> (cutFresh))
  ** ((( &( "ncutAfterKeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) (((min (α := Int)) ((cutAfterKeep + a)) (((max (α := Int)) ((keep + a)) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62)))))))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "keep" ) )) # Int64 |-> (keep))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "from" ) )) # Int64 |-> (keep))
  ** ((( &( "ncutFresh" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((cutFresh + a)))))
  ** ((( &( "nkeep" ) )) # Int64 |-> (((min (α := Int)) ((Z.shiftl 1 62)) ((keep + cost)))))
  ** ((( &( "cost" ) )) # Int64 |-> (cost))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "after" ) )) # Int64 |-> (after))
  ** (naive_C_Rules.IntArray.full arr n values)
|--
  “ ((((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((min (α := Int)) (cutFresh) (cutAfterKeep)) + cost)) ”
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  have hs:CostForPrimeState values a b p i keep cutFresh cutAfterKeep after:=by assumption
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  have hc:cost=ElemCost b p v:=by assumption
  have hcost:=elem_cost_bound (p:=p) (x:=v) (show 0≤b ∧ b≤1000000000 by omega)
  rw [←hc] at hcost
  simp only [INF] at hbounds hcost
  simp only [hshift] at *
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_entail_wit_9_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_9_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_9_1
  left
  intro values arr n a b p i keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 2000000000000000) ” &&
  “ (CostForPrime values a b p cutAfterKeep) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hi:i=Zlength values:=by omega
  have hs:CostForPrimeState values a b p (Zlength values) keep cutFresh cutAfterKeep after:=by rw [←hi]; assumption
  have hp:=prime_final (by omega : 0<Zlength values) hs
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  simp only [INF] at hbounds
  have he:min keep (min after cutAfterKeep)=cutAfterKeep:=by omega
  rw [he] at hp
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_entail_wit_9_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_9_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_9_2
  left
  intro values arr n a b p i keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 2000000000000000) ” &&
  “ (CostForPrime values a b p cutAfterKeep) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hi:i=Zlength values:=by omega
  have hs:CostForPrimeState values a b p (Zlength values) keep cutFresh cutAfterKeep after:=by rw [←hi]; assumption
  have hp:=prime_final (by omega : 0<Zlength values) hs
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  simp only [INF] at hbounds
  have he:min keep (min after cutAfterKeep)=cutAfterKeep:=by omega
  rw [he] at hp
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_entail_wit_9_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_9_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_9_3
  left
  intro values arr n a b p i keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full arr n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 2000000000000000) ” &&
  “ (CostForPrime values a b p after) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  have hi:i=Zlength values:=by omega
  have hs:CostForPrimeState values a b p (Zlength values) keep cutFresh cutAfterKeep after:=by rw [←hi]; assumption
  have hp:=prime_final (by omega : 0<Zlength values) hs
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  simp only [INF] at hbounds
  have he:min keep (min after cutAfterKeep)=after:=by omega
  rw [he] at hp
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_cost_for_prime_entail_wit_9_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_9_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.cost_for_prime_entail_wit_9_4
  intro values arr n a b p i keep cutFresh cutAfterKeep after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full arr n values)
|--
  (“ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ (keep = 4611686018427387904) ” &&
  “ (CostForPrime values a b p keep) ”
  &&  (naive_C_Rules.IntArray.full arr n values))
  ||
  (“ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutFresh) ” &&
  “ (cutFresh <= 4611686018427387904) ” &&
  “ ((0 : Int) <= cutAfterKeep) ” &&
  “ (cutAfterKeep <= 4611686018427387904) ” &&
  “ ((0 : Int) <= after) ” &&
  “ (after <= 4611686018427387904) ” &&
  “ ((0 : Int) <= keep) ” &&
  “ (keep <= 2000000000000000) ” &&
  “ (CostForPrime values a b p keep) ”
  &&  (naive_C_Rules.IntArray.full arr n values))
  have hi:i=Zlength values:=by omega
  have hs:CostForPrimeState values a b p (Zlength values) keep cutFresh cutAfterKeep after:=by rw [←hi]; assumption
  have hp:=prime_final (by omega : 0<Zlength values) hs
  have hbounds:=state_cost_bounds (by omega : Zlength values≤1000000) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hs
  simp only [INF] at hbounds
  have he:min keep (min after cutAfterKeep)=keep:=by omega
  rw [he] at hp
  by_cases h:keep=4611686018427387904
  · Left
    flat_entailer <;> first | assumption | exact True.intro | omega
  · Right
    flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_manual
