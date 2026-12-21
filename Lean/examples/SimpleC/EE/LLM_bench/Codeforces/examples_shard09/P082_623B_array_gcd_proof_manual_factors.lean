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
local instance factors_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance factors_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance factors_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_add_factors_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_1
  left
  intro v0 k0 pre v primes nprime all PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  change (naive_C_Rules.Int64Array.full primes 256 all)
  ** ((nprime) # Int |-> (k0))
|--
  EX fs : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 31624) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs))) ” &&
  “ (((@Zlength Int) (fs)) <= 29) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all_2)) = (pre ++ fs)) ” &&
  “ (AddFactorsScan v0 v 2 fs) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2)
  have hs:AddFactorsScan v0 v 2 []:=by rw [PreH3]; exact scan_init PreH4
  Exists ([]:List Int) all
  simp only [Zlength_nil,add_zero,List.append_nil]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_2
  intro v0 k0 pre primes nprime fs all v d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change (naive_C_Rules.Int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (d) (all)))
  ** ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
|--
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 v d fs_2) ” &&
  “ ((Z.rem v d) = (0 : Int)) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2))
  ||
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 v d fs_2) ” &&
  “ (AddFactorsScan v0 v d fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2))
  have hs:=scan_extract PreH16 PreH7 ((rem_dvd (by omega) (by omega)).mp PreH1)
  have hl:=Zlength_replace_Znth (l:=all) (k0+Zlength fs) d
  have he:=prefix_append_write (v:=d) (by omega : 0≤k0+Zlength fs ∧ k0+Zlength fs<Zlength all) PreH15
  have he':sublist 0 (k0+Zlength (fs++[d])) (replace_Znth (k0+Zlength fs) d all)=pre++(fs++[d]):=by
    simpa only [Zlength_app,Zlength_cons,Zlength_nil,zero_add,List.append_assoc,add_assoc] using he
  Left
  Exists (fs++[d]) (replace_Znth (k0+Zlength fs) d all)
  simp only [Zlength_app,Zlength_cons,Zlength_nil,zero_add,add_assoc] at hs he' ⊢
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_3_1
  intro v0 k0 pre primes nprime fs all v d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all)
|--
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= (Z.quot v d)) ” &&
  “ ((Z.quot v d) <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 (Z.quot v d) d fs_2) ” &&
  “ ((Z.rem (Z.quot v d) d) = (0 : Int)) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2))
  ||
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= (Z.quot v d)) ” &&
  “ ((Z.quot v d) <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 (Z.quot v d) d fs_2) ” &&
  “ (AddFactorsScan v0 (Z.quot v d) d fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2))
  have hs:=quotient_scan PreH16 PreH12 PreH1
  have hx:=extract_quotient PreH16 PreH12 PreH1
  have hb:=quotient_bounds PreH2 PreH16 PreH12 PreH1
  Right
  Exists fs all
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_3_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_3_2
  intro v0 k0 pre primes nprime fs all v d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all)
|--
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= (Z.quot v d)) ” &&
  “ ((Z.quot v d) <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 (Z.quot v d) d fs_2) ” &&
  “ ((Z.rem (Z.quot v d) d) = (0 : Int)) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2))
  ||
  (EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= (Z.quot v d)) ” &&
  “ ((Z.quot v d) <= v0) ” &&
  “ (2 <= d) ” &&
  “ (d <= 31624) ” &&
  “ ((d * d) <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ (1 <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsExtract v0 (Z.quot v d) d fs_2) ” &&
  “ (AddFactorsScan v0 (Z.quot v d) d fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2))
  have hs:=quotient_scan PreH16 PreH12 PreH1
  have hx:=extract_quotient PreH16 PreH12 PreH1
  have hb:=quotient_bounds PreH2 PreH16 PreH12 PreH1
  Right
  Exists fs all
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_4
  left
  intro v0 k0 pre primes nprime fs all v d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all)
|--
  EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 29) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsResidual v0 v fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2)
  have hs:=scan_residual PreH15 PreH6 PreH1
  Exists fs all
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_5_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_5_1
  left
  intro v0 k0 pre primes nprime fs all v d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all)
|--
  EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= 31624) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 29) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsScan v0 v (d + 1) fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2)
  have hs:=scan_step PreH17 PreH6 PreH1
  have hl:=factor_count_bound (Zlength_nonneg fs) PreH4 PreH3 PreH17.2.2
  have hd:=trial_bound PreH6 PreH3 PreH8
  Exists fs all
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_5_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_entail_wit_5_2
  left
  intro v0 k0 pre primes nprime fs all v d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all)
|--
  EX fs_2 : (List Int), EX all_2 : (List Int),
  “ (1 <= v0) ” &&
  “ (v0 <= 1000000001) ” &&
  “ (1 <= v) ” &&
  “ (v <= v0) ” &&
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= 31624) ” &&
  “ ((0 : Int) <= k0) ” &&
  “ (k0 <= 200) ” &&
  “ (((@Zlength Int) (pre)) = k0) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 29) ” &&
  “ (((@Zlength Int) (all_2)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs_2)))) (all_2)) = (pre ++ fs_2)) ” &&
  “ (AddFactorsScan v0 v (d + 1) fs_2) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.full primes 256 all_2)
  have hs:=scan_step PreH16 PreH7 PreH1
  have hd:=trial_bound PreH7 PreH4 (by omega)
  Exists fs all
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_return_wit_1
  left
  intro v0 k0 pre primes nprime fs all v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) ((k0 + ((@Zlength Int) (fs))) + 1) ((@sublist Int) ((0 : Int)) (((k0 + ((@Zlength Int) (fs))) + 1)) (((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))))
  ** (naive_C_Rules.Int64Array.seg_shape primes ((k0 + ((@Zlength Int) (fs))) + 1) 256)
|--
  EX fs_2 : (List Int),
  “ (AddFactorsResult v0 fs_2) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs_2))) (pre ++ fs_2))
  ** (naive_C_Rules.Int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs_2))) 256)
  have hs:=residual_append PreH13 PreH1 PreH10
  have he:=prefix_append_write (v:=v) (by omega : 0≤k0+Zlength fs ∧ k0+Zlength fs<Zlength all) PreH12
  Exists (fs++[v])
  simp only [Zlength_app,Zlength_cons,Zlength_nil,zero_add,List.append_assoc]
  rw [he,List.append_assoc]
  have hlen:=hs.2.2
  simp only [Zlength_app,Zlength_cons,Zlength_nil,zero_add] at hlen
  simp only [add_assoc]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_return_wit_2
  left
  intro v0 k0 pre primes nprime fs all v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs)))))
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs))) ((@sublist Int) ((0 : Int)) ((k0 + ((@Zlength Int) (fs)))) (all)))
  ** (naive_C_Rules.Int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs))) 256)
|--
  EX fs_2 : (List Int),
  “ (AddFactorsResult v0 fs_2) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (fs_2))) ” &&
  “ (((@Zlength Int) (fs_2)) <= 30) ”
  &&  ((nprime) # Int |-> ((k0 + ((@Zlength Int) (fs_2)))))
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) (k0 + ((@Zlength Int) (fs_2))) (pre ++ fs_2))
  ** (naive_C_Rules.Int64Array.seg_shape primes (k0 + ((@Zlength Int) (fs_2))) 256)
  have hs:=residual_one PreH13 PreH1 PreH10
  Exists fs
  rw [PreH12]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_partial_solve_wit_5_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_partial_solve_wit_5_pure
  left
  intro v0 k0 pre primes nprime fs all v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full primes 256 ((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "nprime" ) )) # Ptr |-> (nprime))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((nprime) # Int |-> (((k0 + ((@Zlength Int) (fs))) + 1)))
|--
  “ (((@Zlength Int) (((@replace_Znth Int) ((k0 + ((@Zlength Int) (fs)))) (v) (all)))) = 256) ”
  have hl:=Zlength_replace_Znth (l:=all) (k0+Zlength fs) v
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_add_factors_which_implies_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_which_implies_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_which_implies_wit_1
  left
  intro k0 pre primes PreH1 PreH2 PreH3
  change (naive_C_Rules.Int64Array.seg primes (0 : Int) k0 pre)
  ** (naive_C_Rules.Int64Array.seg_shape primes k0 256)
|--
  EX all : (List Int),
  “ (((@Zlength Int) (all)) = 256) ” &&
  “ (((@sublist Int) ((0 : Int)) (k0) (all)) = pre) ”
  &&  (naive_C_Rules.Int64Array.full primes 256 all)
  exact prefix_shape_full primes k0 256 pre ⟨PreH1,by omega⟩ PreH3

theorem proof_of_add_factors_which_implies_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_which_implies_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.add_factors_which_implies_wit_2
  left
  intro all m nprime primes PreH1 PreH2 PreH3
  change ((nprime) # Int |-> (m))
  ** (naive_C_Rules.Int64Array.full primes 256 all)
|--
  ((nprime) # Int |-> (m))
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) m ((@sublist Int) ((0 : Int)) (m) (all)))
  ** (naive_C_Rules.Int64Array.seg_shape primes m 256)
  sep_apply (full_prefix_shape primes m 256 all ⟨PreH1,PreH2⟩)
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_manual
