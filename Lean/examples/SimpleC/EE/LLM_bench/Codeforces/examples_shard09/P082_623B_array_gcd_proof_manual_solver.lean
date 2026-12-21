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
local instance solver_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance solver_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance solver_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_1
  left
  intro values arr n a b primes PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  change (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.full_shape primes 256)
|--
  EX ps : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (60 * ((-1) + 1))) ” &&
  “ (((@Zlength Int) (ps)) = (0 : Int)) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) (-1) ps) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) (0 : Int) ps)
  ** (naive_C_Rules.Int64Array.seg_shape primes (0 : Int) 256)
  have hs:=coverage_initial (Znth 0 values 0) (Znth (n-1) values 0)
  generalize hcap : (256 : Int) = cap at *
  Exists ([]:List Int)
  sep_apply (naive_C_Rules.Int64Array.full_shape_to_seg_shape primes cap)
  rel_rw [naive_C_Rules.Int64Array.seg_empty primes 0 0]
  simp only [Zlength_nil]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_2
  left
  intro values arr n a b primes ps d nprime fs fs_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.Int64Array.seg primes (0 : Int) ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) ((ps ++ fs) ++ fs_2))
  ** (naive_C_Rules.Int64Array.seg_shape primes ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) 256)
  ** (naive_C_Rules.IntArray.full arr n values)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (d + 1)) ” &&
  “ ((d + 1) <= 2) ” &&
  “ ((0 : Int) <= ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2)))) ” &&
  “ (((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) <= (60 * ((d + 1) + 1))) ” &&
  “ (((@Zlength Int) (ps_2)) = ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) (d + 1) ps_2) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) ps_2)
  ** (naive_C_Rules.Int64Array.seg_shape primes ((nprime + ((@Zlength Int) (fs))) + ((@Zlength Int) (fs_2))) 256)
  have hs:=coverage_step PreH21 PreH4 PreH1
  have hl:Zlength (ps++fs++fs_2)=nprime+Zlength fs+Zlength fs_2:=by rw [Zlength_app,Zlength_app,PreH20]
  Exists (ps++fs++fs_2)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_3
  left
  intro values arr n a b primes ps d nprime PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps_2)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps_2 (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps_2) ” &&
  “ ((0 : Int) <= (Z.shiftl 1 62)) ” &&
  “ ((Z.shiftl 1 62) <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps_2 (0 : Int) (Z.shiftl 1 62)) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps_2)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
  have hd:d=2:=by omega
  have hs:CandidateCoverage (Znth 0 values 0) (Znth (n-1) values 0) 2 ps:=by simpa only [hd] using PreH15
  have hp:∀j:Int,0≤j ∧ j<nprime → 2≤Znth j ps 0:=by
    intro j hj
    exact Forall.iff_forall_mem.mp hs.1 _ (nth_member ps j (by omega))
  have hb:=best_initial values ps a b
  change BestPrefixCost values a b ps 0 (Z.shiftl 1 62) at hb
  have hshift:Z.shiftl 1 62=4611686018427387904:=by rfl
  Exists ps
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_4_1
  left
  intro values arr n a b primes ps i nprime best retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps_2)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps_2 (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps_2 (i + 1) retval) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps_2)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
  have hv:CostForPrime values a b (Znth i ps 0) retval:=by simpa only [sub_zero] using PreH2
  have hs:=best_step (by omega) PreH23 hv
  rw [min_eq_right (by omega)] at hs
  Exists ps
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_4_2
  left
  intro values arr n a b primes ps i nprime best retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps_2)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps_2 (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps_2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps_2 (i + 1) best) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps_2)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
  have hv:CostForPrime values a b (Znth i ps 0) retval:=by simpa only [sub_zero] using PreH2
  have hs:=best_step (by omega) PreH23 hv
  rw [min_eq_left (by omega)] at hs
  Exists ps
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_5
  left
  intro values arr n a b primes ps i nprime best PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.Int64Array.full_shape primes 256)
  ** (naive_C_Rules.IntArray.full arr n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (Spec a b values best) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.full_shape primes 256)
  have hi:i=Zlength ps:=by omega
  have hb:BestPrefixCost values a b ps (Zlength ps) best:=by rw [←hi]; exact PreH21
  have ha:=bounds_forall (a:=values) (fun q hq => PreH11 q (by omega))
  have hc:CandidateCoverage (Znth 0 values 0) (Znth (Zlength values-1) values 0) 2 ps:=by
    rw [←PreH10]
    exact PreH18
  have hs:=best_final ⟨by omega,by omega⟩ ⟨PreH4,PreH5⟩ PreH6 ha hc hb
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_partial_solve_wit_4_pure
  left
  intro values arr n a b primes ps d nprime fs PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full arr n values)
  ** ((( &( "nprime" ) )) # Int |-> ((nprime + ((@Zlength Int) (fs)))))
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) (nprime + ((@Zlength Int) (fs))) (ps ++ fs))
  ** (naive_C_Rules.Int64Array.seg_shape primes (nprime + ((@Zlength Int) (fs))) 256)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "primes" ) )) # Ptr |-> (primes))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (((@Zlength Int) ((ps ++ fs))) = (nprime + ((@Zlength Int) (fs)))) ”
  have hl:Zlength (ps++fs)=nprime+Zlength fs:=by rw [Zlength_app,PreH17]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_which_implies_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_which_implies_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_which_implies_wit_1
  left
  intro ps nprime primes PreH1 PreH2
  change (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
|--
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 256) ”
  &&  (naive_C_Rules.Int64Array.full_shape primes 256)
  sep_apply (prefix_shape_forget primes nprime 256 ps ⟨PreH1,PreH2⟩)
  entailer!

theorem proof_of_solver_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_4_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_goal.solver_entail_wit_4_3
  left
  intro values arr n a b primes ps i nprime best retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
|--
  EX ps_2 : (List Int),
  “ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nprime) ” &&
  “ ((0 : Int) <= nprime) ” &&
  “ (nprime <= 180) ” &&
  “ (((@Zlength Int) (ps_2)) = nprime) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nprime)) -> (2 <= (Znth j ps_2 (0 : Int)))) ” &&
  “ (CandidateCoverage (Znth (0 : Int) values (0 : Int)) (Znth (n - 1) values (0 : Int)) 2 ps_2) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 4611686018427387904) ” &&
  “ (BestPrefixCost values a b ps_2 (i + 1) best) ”
  &&  (naive_C_Rules.IntArray.full arr n values)
  ** (naive_C_Rules.Int64Array.seg primes (0 : Int) nprime ps_2)
  ** (naive_C_Rules.Int64Array.seg_shape primes nprime 256)
  have hv:CostForPrime values a b (Znth i ps 0) retval:=by simpa only [sub_zero] using PreH2
  have hs:=best_step (by omega) PreH22 hv
  rw [min_eq_left (by omega)] at hs
  Exists ps
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_proof_manual
