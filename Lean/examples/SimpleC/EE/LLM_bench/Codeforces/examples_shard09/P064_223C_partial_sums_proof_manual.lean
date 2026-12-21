import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


private theorem appended_bounds (xs:List Int) (x lo hi:Int)
    (hb:∀i,0 ≤ i ∧ i< Zlength xs → lo ≤ Znth i xs 0 ∧ Znth i xs 0< hi) (hx:lo ≤ x ∧ x< hi):
    ∀i,0 ≤ i ∧ i< Zlength (xs++[x]) → lo ≤ Znth i (xs++[x]) 0 ∧ Znth i (xs++[x]) 0< hi := by
  intro i hi'
  rw[Zlength_app,Zlength_cons,Zlength_nil] at hi'
  by_cases h:i< Zlength xs
  · have he:Znth i (xs++[x]) 0=Znth i xs 0:=ListLib.app_Znth1 0 xs _ i (by change 0 ≤ i ∧ i< Zlength xs;omega)
    rw[he]
    exact hb i ⟨hi'.1,h⟩
  · have he:i=Zlength xs:=by omega
    rw[he,app_Znth2 0 xs _ (Zlength xs) (le_refl _),Int.sub_self]
    exact hx

private noncomputable def canonical_power_entail_wit_1 : Prop :=
(
forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  TT && emp 
|--
  “ ((0 : Int) <= b) ” &&
  “ (b < 1000000007) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem b 1000000007)) ” &&
  “ ((Z.rem b 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < 1000000007) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= e) ” &&
  “ (PowerLoopState b e 1 (Z.rem b 1000000007) e) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) ,
  TT && emp 
|--
  “ (PowerLoopState b e 1 (Z.rem b 1000000007) e) ” &&
  “ ((Z.rem b 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem b 1000000007)) ”
  &&  emp
)

theorem proof_of_power_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.power_entail_wit_1 := by
  change canonical_power_entail_wit_1
  unfold canonical_power_entail_wit_1
  right
  intro b e H1 H2 H3 H4
  rw[rem_eq_mod b H1]
  have hb:=mod_bounds b
  intro state hh
  exact ⟨power_initial b e H3,hb.2,hb.1,hh.2⟩

private noncomputable def canonical_power_entail_wit_2_1 : Prop :=
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= b) ” &&
  “ (b < 1000000007) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) ” &&
  “ ((Z.rem (b_2 * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (r * b_2) 1000000007)) ” &&
  “ ((Z.rem (r * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ (PowerLoopState b e (Z.rem (r * b_2) 1000000007) (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PowerLoopState b e (Z.rem (r * b_2) 1000000007) (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.rem (r * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (r * b_2) 1000000007)) ” &&
  “ ((Z.rem (b_2 * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) ”
  &&  emp
)

theorem proof_of_power_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.power_entail_wit_2_1 := by
  change canonical_power_entail_wit_2_1
  unfold canonical_power_entail_wit_2_1
  right
  intro b e b_2 r e_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have he:=shift_odd e_2 H13
  have hb:=shift_bounds e_2 H9
  rw[he] at H11
  have hs:=power_odd_step b e r b_2 (Z.shiftr e_2 1) hb.1 H11
  rw[rem_eq_mod (r*b_2) (mul_nonneg H7 H5),rem_eq_mod (b_2*b_2) (mul_nonneg H5 H5)]
  have hr:=mod_bounds (r*b_2)
  have hbb:=mod_bounds (b_2*b_2)
  intro state hh
  exact ⟨hs,by change _ ≤ e;omega,hb.1,hr.2,hr.1,hbb.2,hbb.1,hh.2⟩

private noncomputable def canonical_power_entail_wit_2_2 : Prop :=
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= b) ” &&
  “ (b < 1000000007) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) ” &&
  “ ((Z.rem (b_2 * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 1000000007) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ (PowerLoopState b e r (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 ≠ (0 : Int))) (PreH13 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (PowerLoopState b e r (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.rem (b_2 * b_2) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) ”
  &&  emp
)

theorem proof_of_power_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.power_entail_wit_2_2 := by
  change canonical_power_entail_wit_2_2
  unfold canonical_power_entail_wit_2_2
  right
  intro b e b_2 r e_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have he:=shift_even e_2 H13
  have hb:=shift_bounds e_2 H9
  rw[he] at H11
  have hs:=power_even_step b e r b_2 (Z.shiftr e_2 1) hb.1 H11
  rw[rem_eq_mod (b_2*b_2) (mul_nonneg H5 H5)]
  have hbb:=mod_bounds (b_2*b_2)
  intro state hh
  exact ⟨hs,by change _ ≤ e;omega,hb.1,hbb.2,hbb.1,hh.2⟩

private noncomputable def canonical_power_return_wit_1 : Prop :=
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 = (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= r) ” &&
  “ (r < 1000000007) ” &&
  “ (ModPower b e r) ”
  &&  emp
) ∨
(
forall (b : Int) (e : Int) (b_2 : Int) (r : Int) (e_2 : Int) ,
forall (PreH1 : ((0 : Int) <= b)) (PreH2 : (b < 1000000007)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 1000000007)) (PreH9 : ((0 : Int) <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2)) (PreH12 : (e_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (ModPower b e r) ”
  &&  emp
)

theorem proof_of_power_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.power_return_wit_1 := by
  change canonical_power_return_wit_1
  unfold canonical_power_return_wit_1
  right
  intro b e b_2 r e_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  rw[H12] at H11
  intro state hh
  exact ⟨power_final b e r b_2 ⟨H7,H8⟩ H11,hh.2⟩

private noncomputable def canonical_solver_safety_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (naive_C_Rules.Int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
  ** (naive_C_Rules.Int64Array.undef_seg coef d n)
|--
  “ (((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (naive_C_Rules.Int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
  ** (naive_C_Rules.Int64Array.undef_seg coef d n)
|--
  “ (((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval)) ”
)

theorem proof_of_solver_safety_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_safety_wit_13 := by
  change canonical_solver_safety_wit_13
  unfold canonical_solver_safety_wit_13
  right
  intro values a n k out coef coefficients d retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hc:=H13 (d-1) (by omega)
  have hr:=rem_bounds (Znth (d-1) coefficients 0) hc.1
  have hk:=rem_bounds (k-1+d) (by omega)
  have hp:=rem_bounds (Z.rem (Znth (d-1) coefficients 0) 1000000007*Z.rem (k-1+d) 1000000007) (mul_nonneg hr.1 hk.1)
  have hb:=mod_product_bounds _ retval hp ⟨H1,H2⟩
  simp only[Int.sub_zero]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (naive_C_Rules.Int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
  ** (naive_C_Rules.Int64Array.undef_seg coef d n)
|--
  “ (((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Int) (coefficients)) = d)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients)) ,
  (naive_C_Rules.Int64Array.seg coef (0 : Int) d coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
  ** (naive_C_Rules.Int64Array.undef_seg coef d n)
|--
  “ (((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007))) ”
)

theorem proof_of_solver_safety_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_safety_wit_15 := by
  change canonical_solver_safety_wit_15
  unfold canonical_solver_safety_wit_15
  right
  intro values a n k out coef coefficients d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have hc:=H10 (d-1) (by omega)
  have hr:=rem_bounds (Znth (d-1) coefficients 0) hc.1
  have hk:=rem_bounds (k-1+d) (by omega)
  have hb:=mod_product_bounds _ _ hr hk
  simp only[Int.sub_zero]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_36 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  “ ((s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  “ ((s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)))) ”
)

theorem proof_of_solver_safety_wit_36 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_safety_wit_36 := by
  change canonical_solver_safety_wit_36
  unfold canonical_solver_safety_wit_36
  right
  intro values a n k out coef coefficients written i j s H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hv:=H7 j (by omega)
  have hc:=H9 (i-j) (by omega)
  have hr:=rem_bounds (Znth j values 0) hv.1
  have hb:=mod_product_bounds _ _ hc hr
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_37 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  “ (((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "coef" ) )) # Ptr |-> (coef))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  “ (((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) ”
)

theorem proof_of_solver_safety_wit_37 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_safety_wit_37 := by
  change canonical_solver_safety_wit_37
  unfold canonical_solver_safety_wit_37
  right
  intro values a n k out coef coefficients written i j s H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hv:=H7 j (by omega)
  have hc:=H9 (i-j) (by omega)
  have hr:=rem_bounds (Znth j values 0) hv.1
  have hb:=mod_product_bounds _ _ hc hr
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
  ** (naive_C_Rules.Int64Array.undef_full coef n)
|--
  EX written : (List Int),
  “ (k = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (written)) = (0 : Int)) ” &&
  “ (IdentityPrefix values written) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (0 : Int) written)
  ** (naive_C_Rules.Int64Array.undef_seg out (0 : Int) n)
  ** (naive_C_Rules.Int64Array.undef_full coef n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ (IdentityPrefix values (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro values n k H1 H2 H3 H4 H5 H6 H7
  intro state hh
  exact ⟨identity_empty values,rfl,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) (written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full coef n)
|--
  EX written_2 : (List Int),
  “ (k = (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (written_2)) = (i + 1)) ” &&
  “ (IdentityPrefix values written_2) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) written_2)
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) n)
  ** (naive_C_Rules.Int64Array.undef_full coef n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  TT && emp 
|--
  “ (IdentityPrefix values (written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((written ++ ((Z.rem (Znth i values (0 : Int)) 1000000007) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro values n k written i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have hv:=H6 i ⟨H7,H1⟩
  rw[rem_eq_mod _ hv.1,Int.emod_eq_of_lt hv.1 (by change _<1000000007;omega)]
  intro state hh
  exact ⟨identity_step values written i H9 H7 H10,by change Zlength (written++[Znth i values 0])=i+1;rw[Zlength_app,Zlength_cons,Zlength_nil,H9];omega,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (((coef + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (naive_C_Rules.Int64Array.undef_seg coef 1 n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
|--
  EX coefficients : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (coefficients)) = 1) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < 1)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
  ** (naive_C_Rules.Int64Array.seg coef (0 : Int) 1 coefficients)
  ** (naive_C_Rules.Int64Array.undef_seg coef 1 n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coef : Int) ,
forall (PreH1 : (1 <= 9223372036854775807)) (PreH2 : (1 >= (-9223372036854775808))) (PreH3 : (k ≠ (0 : Int))) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (((coef + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  EX coefficients : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (coefficients)) = 1) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < 1)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients) ”
  &&  (naive_C_Rules.Int64Array.seg coef (0 : Int) 1 coefficients)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro values n k coef H1 H2 H3 H4 H5 H6 H7 H8 H9
  sep_apply (naive_C_Rules.Int64Array.seg_single coef 0 1)
  intro state hh
  refine ⟨[1],by change 1 ≤ k;omega,H5,H6,H7,H9,H8,(by change (1:Nat) ≤ 1;omega),H6,rfl,?_,coefficient_initial k,hh⟩
  intro q hq
  have hq':q=0:=by omega
  subst q
  change 0 ≤ (1:Int) ∧ 1<1000000007
  omega

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  (naive_C_Rules.Int64Array.seg coef (0 : Int) (d + 1) (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg coef (d + 1) n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
|--
  EX coefficients_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (d + 1)) ” &&
  “ ((d + 1) <= n) ” &&
  “ (((@Zlength Int) (coefficients_2)) = (d + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (d + 1))) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
  ** (naive_C_Rules.Int64Array.seg coef (0 : Int) (d + 1) coefficients_2)
  ** (naive_C_Rules.Int64Array.undef_seg coef (d + 1) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2) retval)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Int) (coefficients)) = d)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients)) ,
  TT && emp 
|--
  “ (CoefficientPrefix k (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (d + 1))) -> (((0 : Int) <= (Znth q (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth q (coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))) (0 : Int)) < 1000000007))) ” &&
  “ (((@Zlength Int) ((coefficients ++ ((Z.rem ((Z.rem ((Z.rem (Znth ((d - 1) - (0 : Int)) coefficients (0 : Int)) 1000000007) * (Z.rem ((k - 1) + d) 1000000007)) 1000000007) * retval) 1000000007) :: (@List.nil Int))))) = (d + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro values n k coefficients d retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hc:=H13 (d-1) (by omega)
  have hr:=mod_bounds (Znth (d-1) coefficients 0)
  have hk:=mod_bounds (k-1+d)
  have hp:=mod_bounds ((Znth (d-1) coefficients 0%modulus)*((k-1+d)%modulus))
  simp only[Int.sub_zero]
  rw[rem_eq_mod _ hc.1,rem_eq_mod _ (by omega:0 ≤ k-1+d),rem_eq_mod _ (mul_nonneg hr.1 hk.1),rem_eq_mod _ (mul_nonneg hp.1 H1)]
  let value:=(((Znth (d-1) coefficients 0%modulus)*((k-1+d)%modulus))%modulus*retval)%modulus
  have hv:0 ≤ value ∧ value< modulus:=mod_bounds _
  have hs:=coefficient_append k coefficients d value H12 H10 H14 (by change value=_;dsimp only[value];rw[H3];rfl)
  have hb:=appended_bounds coefficients value 0 modulus (fun q hq=>H13 q (by omega)) hv
  intro state hh
  exact ⟨hs,fun q hq=>hb q (by rw[Zlength_app,Zlength_cons,Zlength_nil,H12];omega),by change Zlength (coefficients++[value])=d+1;rw[Zlength_app,Zlength_cons,Zlength_nil,H12];omega,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full out n)
  ** (naive_C_Rules.Int64Array.seg coef (0 : Int) d coefficients)
  ** (naive_C_Rules.Int64Array.undef_seg coef d n)
|--
  EX coefficients_2 : (List Int), EX written : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (written)) = (0 : Int)) ” &&
  “ (ConvolutionPrefix values coefficients_2 written) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients_2)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (0 : Int) written)
  ** (naive_C_Rules.Int64Array.undef_seg out (0 : Int) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (d : Int) ,
forall (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Int) (coefficients)) = d)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < d)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients)) ,
  TT && emp 
|--
  “ (ConvolutionPrefix values coefficients (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro values n k coefficients d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hd:d=n:=by omega
  subst d
  intro state hh
  exact ⟨convolution_empty values coefficients,rfl,(fun q hq=>H11 q (by omega)),hh.2⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  EX coefficients_2 : (List Int), EX written_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (written_2)) = i) ” &&
  “ (ConvolutionPrefix values coefficients_2 written_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1000000007) ” &&
  “ (ConvolutionAccumulator values coefficients_2 i (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients_2)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written_2)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  TT && emp 
|--
  “ (ConvolutionAccumulator values coefficients i (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro values n k coefficients written i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro state hh
  exact ⟨accumulator_initial values coefficients i,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  EX coefficients_2 : (List Int), EX written_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (written_2)) = i) ” &&
  “ (ConvolutionPrefix values coefficients_2 written_2) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)) ” &&
  “ ((Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007) < 1000000007) ” &&
  “ (ConvolutionAccumulator values coefficients_2 i (j + 1) (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients_2)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written_2)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  TT && emp 
|--
  “ (ConvolutionAccumulator values coefficients i (j + 1) (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)) ” &&
  “ ((Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007) < 1000000007) ” &&
  “ ((0 : Int) <= (Z.rem (s + ((Znth (i - j) coefficients (0 : Int)) * (Z.rem (Znth j values (0 : Int)) 1000000007))) 1000000007)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro values n k coefficients written i j s H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hv:=H7 j (by omega)
  have hc:=H9 (i-j) (by omega)
  have hr:=mod_bounds (Znth j values 0)
  rw[rem_eq_mod _ hv.1,rem_eq_mod _ (by have hp:=mul_nonneg hc.1 hr.1;omega)]
  have hb:=mod_bounds (s+Znth (i-j) coefficients 0*(Znth j values 0%modulus))
  intro state hh
  exact ⟨accumulator_step values coefficients i j s H15 H19,hb.2,hb.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) (written ++ (s :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients)
|--
  EX coefficients_2 : (List Int), EX written_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (coefficients_2)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients_2 (0 : Int))) ∧ ((Znth q coefficients_2 (0 : Int)) < 1000000007))) ” &&
  “ (CoefficientPrefix k coefficients_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (written_2)) = (i + 1)) ” &&
  “ (ConvolutionPrefix values coefficients_2 written_2) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients_2)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) written_2)
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) (j : Int) (s : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (i + 1))) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s)) ,
  TT && emp 
|--
  “ (ConvolutionPrefix values coefficients (written ++ (s :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((written ++ (s :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro values n k coefficients written i j s H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hj:j=i+1:=by omega
  rw[hj] at H19
  intro state hh
  exact ⟨convolution_append values coefficients written i s H13 H11 H14 H19,by change Zlength (written++[s])=i+1;rw[Zlength_app,Zlength_cons,Zlength_nil,H13];omega,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
  ** (naive_C_Rules.Int64Array.undef_full coef n)
|--
  EX out_spec : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  k values out_spec) ” &&
  “ (k = (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full out n out_spec)
  ** (naive_C_Rules.Int64Array.undef_full coef n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (k = (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (written)) = i)) (PreH10 : (IdentityPrefix values written)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  (0 : Int) values written) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro values n k written i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro state hh
  exact ⟨identity_final values written (by omega) H10,hh.2⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (out : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full coef n coefficients)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i written)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  EX out_spec_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  k values out_spec_2) ” &&
  “ (k ≠ (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full out n out_spec_2)
  ** (naive_C_Rules.Int64Array.full_shape coef n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (coef : Int) (coefficients : (List Int)) (written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (coefficients)) = n)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q coefficients (0 : Int))) ∧ ((Znth q coefficients (0 : Int)) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written)) ,
  (naive_C_Rules.Int64Array.full coef n coefficients)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.Spec  k values written) ”
  &&  (naive_C_Rules.Int64Array.full_shape coef n)
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  right
  intro values n k coef coefficients written i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hs:=convolution_final k values coefficients written H2 (by omega) (by omega) H10 (by omega) H14 (fun q hq=>by have hv:=H7 q (by omega);change 0 ≤ _ ∧ _<1000000007;omega)
  intro state hh
  exact ⟨hs,naive_C_Rules.Int64Array.full_to_full_shape coef n coefficients state hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_proof_manual
