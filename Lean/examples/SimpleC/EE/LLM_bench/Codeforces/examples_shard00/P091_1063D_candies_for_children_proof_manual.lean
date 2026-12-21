import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal
set_option maxHeartbeats 250000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option maxErrors 1000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem quot_range (a d cap:Int) (hc:0≤cap) (ha:-cap≤a ∧ a≤cap) (hd:0<d):
    -cap≤Z.quot a d ∧ Z.quot a d≤cap:=by
  have hp:=mul_nonneg hc (show 0≤d-1 by omega)
  exact ⟨Z.quot_le_lower_bound a d (-cap) hd (by nlinarith only[ha.1,hp]),
    Z.quot_le_upper_bound a d cap hd (by nlinarith only[ha.2,hp])⟩

theorem proof_of_maxll_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.maxll_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.maxll_return_wit_1
  left
  intro a b H1 H2 H3 H4 H5
  intro heap hh
  have hm:MaxResult a b a:=by unfold MaxResult;rw[max_eq_left (by omega)]
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (MaxResult a b a) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hsp heap hh⟩

theorem proof_of_maxll_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.maxll_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.maxll_return_wit_2
  left
  intro a b H1 H2 H3 H4 H5
  intro heap hh
  have hm:MaxResult a b b:=by unfold MaxResult;rw[max_eq_right (by omega)]
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (MaxResult a b b) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hsp heap hh⟩

theorem proof_of_minll_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.minll_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.minll_return_wit_1
  left
  intro a b H1 H2 H3 H4 H5
  intro heap hh
  have hm:MinResult a b a:=by unfold MinResult;rw[min_eq_left (by omega)]
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (MinResult a b a) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hsp heap hh⟩

theorem proof_of_minll_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.minll_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.minll_return_wit_2
  left
  intro a b H1 H2 H3 H4 H5
  intro heap hh
  have hm:MinResult a b b:=by unfold MinResult;rw[min_eq_right (by omega)]
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (MinResult a b b) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hsp heap hh⟩

theorem proof_of_ceildiv_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.ceildiv_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.ceildiv_return_wit_1
  left
  intro a b H1 H2 H3 H4 H5
  intro heap hh
  have hc:=ceil_positive a b (by omega) (by omega)
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((((Z.quot ((a + b) - 1) b) - 1) * b) < a) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (a <= ((Z.quot ((a + b) - 1) b) * b)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hsp heap hh⟩

theorem proof_of_ceildiv_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.ceildiv_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.ceildiv_return_wit_2
  left
  intro a b H1 H2 H3 H4 H5
  intro heap hh
  have hc:=ceil_nonpositive a b (by omega) (by omega)
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((((Z.quot a b) - 1) * b) < a) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (a <= ((Z.quot a b) * b)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hsp heap hh⟩

theorem proof_of_check_entail_wit_1_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_entail_wit_1_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_entail_wit_1_1
  left
  intro old_best L R_2 q n x k add best retval retval_2 retval_3 retval_4 retval_5 retval_6 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((((k - x) + add) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hquotBound1:=quot_range ((((k - x) + add) - 1)) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hceil2:=ceil_range (k-x+add-x) q retval_2 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  have hceil4:=ceil_range (k-x+add+n) (q+1) retval_4 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  have hnum:Z.quot (k-x+add-1) q=Z.quot (k-x) q:=congrArg (fun z=>Z.quot z q) (by omega)
  have hf:CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6:=by
    apply feasible_positive n x k L R_2 q add retval_2 retval_4 retval_5 retval_6
      (by omega) (by omega) (by omega) (by omega) (by omega) hadd H21
      ⟨H6,H7⟩ ⟨H3,H4⟩
    · change retval_5=max (max L retval_2) retval_4
      rw[H2,H5]
    · change retval_6=min (min R_2 (Z.quot (k-x) q)) (Z.quot (k-x+add+2*n-x) (q+1))
      rw[H1,H8,hnum]
  unfold MinResult at H1
  unfold MaxResult at H2
  unfold MaxResult at H5
  unfold MinResult at H8
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> (old_best)) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (1 <= x) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (x <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (n <= L) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (L <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (R_2 <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : ((0 : Int) <= q) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (q <= (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : ((0 : Int) <= add) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (add <= 1) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (((k - x) + add) = ((k - x) + add)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (L <= retval_5) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (retval_6 <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((-1) <= old_best) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (old_best <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (QuotientBlock k L R_2 q) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (CandySearchBlock n x k L R_2 add old_best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp heap hh⟩

theorem proof_of_check_entail_wit_1_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_entail_wit_1_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_entail_wit_1_2
  left
  intro old_best L R_2 q n x k add best retval retval_2 retval_3 retval_4 retval_5 retval_6 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((((k - x) + add) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hquotBound1:=quot_range (((k - x) + add)) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hceil2:=ceil_range (k-x+add-x) q retval_2 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  have hceil4:=ceil_range (k-x+add+n) (q+1) retval_4 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  have hnum:Z.quot (k-x+add) q=Z.quot (k-x) q:=congrArg (fun z=>Z.quot z q) (by omega)
  have hf:CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6:=by
    apply feasible_positive n x k L R_2 q add retval_2 retval_4 retval_5 retval_6
      (by omega) (by omega) (by omega) (by omega) (by omega) hadd H21
      ⟨H6,H7⟩ ⟨H3,H4⟩
    · change retval_5=max (max L retval_2) retval_4
      rw[H2,H5]
    · change retval_6=min (min R_2 (Z.quot (k-x) q)) (Z.quot (k-x+add+2*n-x) (q+1))
      rw[H1,H8,hnum]
  unfold MinResult at H1
  unfold MaxResult at H2
  unfold MaxResult at H5
  unfold MinResult at H8
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> (old_best)) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (1 <= x) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (x <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (n <= L) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (L <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (R_2 <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : ((0 : Int) <= q) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (q <= (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : ((0 : Int) <= add) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (add <= 1) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (((k - x) + add) = ((k - x) + add)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (L <= retval_5) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (retval_6 <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((-1) <= old_best) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (old_best <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (QuotientBlock k L R_2 q) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (CandySearchBlock n x k L R_2 add old_best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp heap hh⟩

theorem proof_of_check_entail_wit_1_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_entail_wit_1_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_entail_wit_1_3
  left
  intro old_best L R_2 q n x k add best retval retval_2 retval_3 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((((k - x) + add) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hq:q=0:=by omega
  have hf:CandyFeasibleInterval n x k L R_2 q add retval_2 retval_3:=by
    have hblock:QuotientBlock k L R_2 0:=by rw[←hq];exact H20
    have hcl:retval-1<k-x+add+n ∧ k-x+add+n≤retval:=by simpa only[hq,Int.zero_add,Int.mul_one] using And.intro H3 H4
    have hf:=feasible_zero n x k L R_2 add retval retval_2 retval_3
      (by omega) (by omega) (by omega) (by omega) hadd hblock (by omega) hcl H2
      (by rw[H1,hq];rfl)
    exact hf
  unfold MinResult at H1
  unfold MaxResult at H2
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> (old_best)) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (1 <= x) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (x <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (n <= L) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (L <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (R_2 <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : ((0 : Int) <= q) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (q <= (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : ((0 : Int) <= add) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (add <= 1) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (((k - x) + add) = ((k - x) + add)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (L <= retval_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (retval_3 <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((-1) <= old_best) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (old_best <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (QuotientBlock k L R_2 q) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (CandyFeasibleInterval n x k L R_2 q add retval_2 retval_3) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (CandySearchBlock n x k L R_2 add old_best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp heap hh⟩

theorem proof_of_check_entail_wit_1_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_entail_wit_1_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_entail_wit_1_4
  left
  intro old_best L R_2 q n x k add best retval retval_2 retval_3 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((((k - x) + add) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hq:q=0:=by omega
  have hf:CandyFeasibleInterval n x k L R_2 q add retval_2 retval_3:=by
    have hblock:QuotientBlock k L R_2 0:=by rw[←hq];exact H20
    have hcl:retval-1<k-x+add+n ∧ k-x+add+n≤retval:=by simpa only[hq,Int.zero_add,Int.mul_one] using And.intro H3 H4
    have hf:=feasible_zero n x k L R_2 add retval retval_2 retval_3
      (by omega) (by omega) (by omega) (by omega) hadd hblock (by omega) hcl H2
      (by rw[H1,hq];rfl)
    exact hf
  unfold MinResult at H1
  unfold MaxResult at H2
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> (old_best)) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (1 <= x) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (x <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (n <= L) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (L <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (R_2 <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : ((0 : Int) <= q) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (q <= (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : ((0 : Int) <= add) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (add <= 1) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (((k - x) + add) = ((k - x) + add)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (L <= retval_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (retval_3 <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((-1) <= old_best) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (old_best <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (QuotientBlock k L R_2 q) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (CandyFeasibleInterval n x k L R_2 q add retval_2 retval_3) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (CandySearchBlock n x k L R_2 add old_best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp heap hh⟩

theorem proof_of_check_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_1
  left
  intro old_best L R_2 q n x k add best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hblock:QuotientBlock k L R_2 0:=by
    have he:q=0:=by omega
    rw[←he]
    exact H15
  have hfinal:=block_zero_impossible n x k L R_2 add old_best H20 hblock (by omega)
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> ((old_best))) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((-1) <= (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((old_best) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (CandySearchBlock n x k L R_2 (add + 1) (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨old_best,hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_check_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_2
  left
  intro old_best L R_2 q n x k add best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hblock:QuotientBlock k L R_2 0:=by
    have he:q=0:=by omega
    rw[←he]
    exact H14
  have hfinal:=block_zero_impossible n x k L R_2 add old_best H19 hblock (by omega)
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> ((old_best))) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((-1) <= (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((old_best) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (CandySearchBlock n x k L R_2 (add + 1) (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨old_best,hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_check_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_3
  left
  intro old_best L R_2 q n x k add best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hblock:QuotientBlock k L R_2 0:=by
    have he:q=0:=by omega
    rw[←he]
    exact H16
  have hfinal:=block_zero_impossible n x k L R_2 add old_best H21 hblock (by omega)
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> ((old_best))) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((-1) <= (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((old_best) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (CandySearchBlock n x k L R_2 (add + 1) (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨old_best,hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_check_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_4
  left
  intro old_best L R_2 q n x k add best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hblock:QuotientBlock k L R_2 0:=by
    have he:q=0:=by omega
    rw[←he]
    exact H16
  have hfinal:=block_zero_impossible n x k L R_2 add old_best H21 hblock (by omega)
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> ((old_best))) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((-1) <= (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((old_best) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (CandySearchBlock n x k L R_2 (add + 1) (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨old_best,hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_check_return_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_5
  left
  intro old_best L R_2 q n x k add best c lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hfinal:=block_update n x k L R_2 add lo hi old_best (by omega) (by omega) H22 H23 (by omega)
  rw[max_eq_right (by omega)] at hfinal
  have hbounds:=block_value_bounds n x k L R_2 (add+1) (hi-n) (by omega) hfinal
  have hsp:
    ((best) # Int64 |-> ((hi - n)))
    |-- ((best) # Int64 |-> ((hi-n))) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((-1) <= (hi-n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((hi-n) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (CandySearchBlock n x k L R_2 (add + 1) (hi-n)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hi-n,hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_check_return_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_6
  left
  intro old_best L R_2 q n x k add best c lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hfinal:=block_empty_interval n x k L R_2 q add lo hi old_best H21 H22 (by omega)
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> ((old_best))) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((-1) <= (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((old_best) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (CandySearchBlock n x k L R_2 (add + 1) (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨old_best,hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_check_return_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_return_wit_7
  left
  intro old_best L R_2 q n x k add best c lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hfinal:=block_update n x k L R_2 add lo hi old_best (by omega) (by omega) H22 H23 (by omega)
  rw[max_eq_left (by omega)] at hfinal
  have hbounds:=block_value_bounds n x k L R_2 (add+1) (old_best) (by omega) hfinal
  have hsp:
    ((best) # Int64 |-> (old_best))
    |-- ((best) # Int64 |-> ((old_best))) := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ((-1) <= (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((old_best) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (CandySearchBlock n x k L R_2 (add + 1) (old_best)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨old_best,hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_check_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_1_pure
  left
  intro old_best L R_2 q n x k add best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range ((((k - x) + add) - 1)) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hp0 : ((-1000000000000) <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (R_2 <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((Z.quot (((k - x) + add) - 1) q) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : ((-1000000000000) <= (Z.quot (((k - x) + add) - 1) q)) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_check_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_2_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_2_pure
  left
  intro old_best L R_2 q n x k add best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((k - x) + add)) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hquotBound1:=quot_range (((k - x) + (0 : Int))) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hp0 : ((-1000000000000) <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (R_2 <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((-1000000000000) <= (Z.quot ((k - x) + add) q)) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : ((Z.quot ((k - x) + add) q) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((Z.quot ((k - x) + (0 : Int)) q) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : ((-1000000000000) <= (Z.quot ((k - x) + (0 : Int)) q)) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_check_partial_solve_wit_8_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_8_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_8_pure
  left
  intro old_best L R_2 q n x k add best retval retval_2 retval_3 retval_4 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range ((((k - x) + add) - 1)) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hceil2:=ceil_range (k-x+add-x) q retval_2 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  have hceil4:=ceil_range (k-x+add+n) (q+1) retval_4 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  unfold MaxResult at H3
  unfold MinResult at H6
  have hp0 : ((-1000000000000) <= retval_4) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (retval_4 <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (retval_3 <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : ((-1000000000000) <= retval_3) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_check_partial_solve_wit_10_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_10_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_10_pure
  left
  intro old_best L R_2 q n x k add best retval retval_2 retval_3 retval_4 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((k - x) + add)) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hceil2:=ceil_range (k-x+add-x) q retval_2 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  have hceil4:=ceil_range (k-x+add+n) (q+1) retval_4 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  unfold MaxResult at H3
  unfold MinResult at H6
  have hp0 : ((-1000000000000) <= retval_4) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (retval_4 <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (retval_3 <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : ((-1000000000000) <= retval_3) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_check_partial_solve_wit_15_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_15_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_15_pure
  left
  intro old_best L R_2 q n x k add best retval retval_2 retval_3 retval_4 retval_5 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range ((((k - x) + add) - 1)) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hquotBound1:=quot_range (((((k - x) + add) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hceil2:=ceil_range (k-x+add-x) q retval_2 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  have hceil4:=ceil_range (k-x+add+n) (q+1) retval_4 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  unfold MaxResult at H1
  unfold MaxResult at H4
  unfold MinResult at H7
  have hp0 : ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (retval <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : ((-1000000000000) <= retval) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_check_partial_solve_wit_16_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_16_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_16_pure
  left
  intro old_best L R_2 q n x k add best retval retval_2 retval_3 retval_4 retval_5 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((k - x) + add)) (q) 1000000000000 (by omega) (by omega) (by omega)
  have hquotBound1:=quot_range (((((k - x) + add) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hquotBound2:=quot_range (((((k - x) + (0 : Int)) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hceil2:=ceil_range (k-x+add-x) q retval_2 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  have hceil4:=ceil_range (k-x+add+n) (q+1) retval_4 1000000000000 (by omega) (by omega) (by omega) (by constructor <;> assumption)
  unfold MaxResult at H1
  unfold MaxResult at H4
  unfold MinResult at H7
  have hp0 : ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) (q + 1)) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : ((-1000000000000) <= (Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) (q + 1))) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (retval <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : ((-1000000000000) <= retval) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_check_partial_solve_wit_17_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_17_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_17_pure
  left
  intro old_best L R_2 q n x k add best retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((((k - x) + add) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hquotBound1:=quot_range (((((k - x) + (0 : Int)) + (2 * n)) - x)) (((0 : Int) + 1)) 1000000000000 (by omega) (by omega) (by omega)
  unfold MaxResult at H1
  have hp0 : ((-1000000000000) <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (R_2 <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) ((0 : Int) + 1)) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : ((-1000000000000) <= (Z.quot ((((k - x) + (0 : Int)) + (2 * n)) - x) ((0 : Int) + 1))) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_check_partial_solve_wit_18_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_18_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.check_partial_solve_wit_18_pure
  left
  intro old_best L R_2 q n x k add best retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hadd:add=0 ∨ add=1:=by omega
  have hquotBound0:=quot_range (((((k - x) + add) + (2 * n)) - x)) ((q + 1)) 1000000000000 (by omega) (by omega) (by omega)
  have hquotBound1:=quot_range (((((k - x) + add) + (2 * n)) - x)) (((0 : Int) + 1)) 1000000000000 (by omega) (by omega) (by omega)
  unfold MaxResult at H1
  have hp0 : ((-1000000000000) <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (R_2 <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1))) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : ((Z.quot ((((k - x) + add) + (2 * n)) - x) (q + 1)) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((Z.quot ((((k - x) + add) + (2 * n)) - x) ((0 : Int) + 1)) <= 1000000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : ((-1000000000000) <= (Z.quot ((((k - x) + add) + (2 * n)) - x) ((0 : Int) + 1))) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_solver_safety_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_safety_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_safety_wit_5
  left
  intro n l r k H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  have hr:=Z.rem_bound_pos_pos (r-l+n) n (by omega) (by omega)
  have hp0 : (((Z.rem ((r - l) + n) n) + 1) <= 9223372036854775807) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Z.rem ((r - l) + n) n) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  repeat' (first | assumption | apply And.intro)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_1
  left
  intro n l r k H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  have hr:=Z.rem_bound_pos_pos (r-l+n) n (by omega) (by omega)
  have hp:=prefix_init n (Z.rem (r-l+n) n+1) k
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (((Z.rem ((r - l) + n) n) + 1) = ((Z.rem ((r - l) + n) n) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((k - 1) = (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (1 <= l) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (l <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (1 <= r) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (r <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (1 <= ((Z.rem ((r - l) + n) n) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (((Z.rem ((r - l) + n) n) + 1) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (n <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (n <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : ((-1) <= (-1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : ((-1) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : (CandySearchPrefix n ((Z.rem ((r - l) + n) n) + 1) k n (-1)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_2_1
  left
  intro n l r k x z cur best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hz:0≤z:=by omega
  have hquot:Z.quot z cur=z/cur:=Int.tdiv_eq_ediv_of_nonneg hz
  have hquot2:Z.quot z (Z.quot z cur)=z/(z/cur):=by change Int.tdiv z (Z.quot z cur)=_;rw[Int.tdiv_eq_ediv_of_nonneg hz,hquot]
  have hqb:=quot_nonnegative z cur hz (by omega)
  obtain ⟨hend,hplateau⟩:=quotient_plateau z cur hz (by omega) (by rw[←hquot];omega)
  have hb:QuotientBlock k cur (2*n) (Z.quot z cur):=by
    intro num hn
    have hr:num≤z/(z/cur):=by rw[←hquot2];omega
    rw[hquot,show k-1=z by omega]
    exact hplateau num ⟨hn.1,hr⟩
  have hp:=prefix_phase0 n x k cur (2*n) best H20
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (x = ((Z.rem ((r - l) + n) n) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (z = (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((Z.quot z cur) = (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (1 <= l) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (l <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (1 <= r) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (r <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (1 <= x) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (x <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (n <= cur) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (cur <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : ((2 * n) <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((0 : Int) <= (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : ((Z.quot z cur) <= (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (QuotientBlock k cur (2 * n) (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : ((-1) <= best) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (best <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp21 : (CandySearchBlock n x k cur (2 * n) (0 : Int) best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp heap hh⟩

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_2_2
  left
  intro n l r k x z cur best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hz:0≤z:=by omega
  have hquot:Z.quot z cur=z/cur:=Int.tdiv_eq_ediv_of_nonneg hz
  have hquot2:Z.quot z (Z.quot z cur)=z/(z/cur):=by change Int.tdiv z (Z.quot z cur)=_;rw[Int.tdiv_eq_ediv_of_nonneg hz,hquot]
  have hqb:=quot_nonnegative z cur hz (by omega)
  obtain ⟨hend,hplateau⟩:=quotient_plateau z cur hz (by omega) (by rw[←hquot];omega)
  have hb:QuotientBlock k cur (Z.quot z (Z.quot z cur)) (Z.quot z cur):=by
    intro num hn
    have hr:num≤z/(z/cur):=by rw[←hquot2];omega
    rw[hquot,show k-1=z by omega]
    exact hplateau num ⟨hn.1,hr⟩
  have hp:=prefix_phase0 n x k cur (Z.quot z (Z.quot z cur)) best H20
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (x = ((Z.rem ((r - l) + n) n) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (z = (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((Z.quot z cur) = (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (1 <= l) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (l <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (1 <= r) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (r <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (1 <= x) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (x <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (n <= cur) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (cur <= (Z.quot z (Z.quot z cur))) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : ((Z.quot z (Z.quot z cur)) <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((0 : Int) <= (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : ((Z.quot z cur) <= (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (QuotientBlock k cur (Z.quot z (Z.quot z cur)) (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : ((-1) <= best) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (best <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp21 : (CandySearchBlock n x k cur (Z.quot z (Z.quot z cur)) (0 : Int) best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp heap hh⟩

theorem proof_of_solver_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_2_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_2_3
  left
  intro n l r k x z cur best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hz:0≤z:=by omega
  have hquot:Z.quot z cur=z/cur:=Int.tdiv_eq_ediv_of_nonneg hz
  have hquot2:Z.quot z (Z.quot z cur)=z/(z/cur):=by change Int.tdiv z (Z.quot z cur)=_;rw[Int.tdiv_eq_ediv_of_nonneg hz,hquot]
  have hqb:=quot_nonnegative z cur hz (by omega)
  have hb:QuotientBlock k cur (2*n) (Z.quot z cur):=by
    rw[H2];apply quotient_zero k cur (2*n) (by omega) (by omega)
    rw[show k-1=z by omega,←hquot];exact H2
  have hp:=prefix_phase0 n x k cur (2*n) best H20
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (x = ((Z.rem ((r - l) + n) n) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (z = (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((Z.quot z cur) = (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (1 <= l) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (l <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (1 <= r) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (r <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (1 <= x) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (x <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (n <= cur) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (cur <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : ((2 * n) <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((0 : Int) <= (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : ((Z.quot z cur) <= (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (QuotientBlock k cur (2 * n) (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : ((-1) <= best) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (best <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp21 : (CandySearchBlock n x k cur (2 * n) (0 : Int) best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp heap hh⟩

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_entail_wit_3
  left
  intro n l r k x z q cur R_2 best old_best new_best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  intro heap hh
  have hp:=phase2_prefix n x k cur R_2 new_best (by omega) H3
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : (x = ((Z.rem ((r - l) + n) n) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (z = (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (n <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (1 <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (k <= 100000000000) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (1 <= l) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (l <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (1 <= r) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (r <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (1 <= x) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (x <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (n <= cur) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (cur <= R_2) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (R_2 <= (2 * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (q = (Z.quot z cur)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((0 : Int) <= q) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (q <= (k - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : ((-1) <= new_best) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (new_best <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (CandySearchPrefix n x k (R_2 + 1) new_best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp heap hh⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_goal.solver_return_wit_1
  left
  intro n l r k x z cur R_2 q best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have hb:CandyArithmeticBest n x k best:=by unfold CandyArithmeticBest;rw[←H1];exact H22
  have hrem:Z.rem (r-l+n) n=(r-l+n)%n:=Int.tmod_eq_emod_of_nonneg (by omega)
  have hspec:=best_spec n l r x k best (by omega) (by omega) (by omega) (by omega) (by omega) (by rw[H2,hrem]) hb
  have hsp:
    TT && emp
    |-- emp := by
    first | exact fun _ h=>h.2 | cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib.Spec  n l r k best) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hsp heap hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_proof_manual
