import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem coeff_left (n m p q : Int) (hn : 0≤n) (hm : 0≤m) (hp : 1≤p) (hq : 1≤q)
    (h : Z.quot n p<Z.quot m q) : Z.quot (Z.quot n p) (p+q)=min (n/p) (m/q)/(p+q) := by
  have en : Z.quot n p=n/p := Int.tdiv_eq_ediv_of_nonneg hn
  have em : Z.quot m q=m/q := Int.tdiv_eq_ediv_of_nonneg hm
  rw[en,em] at h
  rw[en,min_eq_left h.le]
  exact Int.tdiv_eq_ediv_of_nonneg (Int.ediv_nonneg hn (by omega))
private theorem coeff_right (n m p q : Int) (hn : 0≤n) (hm : 0≤m) (hp : 1≤p) (hq : 1≤q)
    (h : Z.quot m q≤Z.quot n p) : Z.quot (Z.quot m q) (p+q)=min (n/p) (m/q)/(p+q) := by
  have en : Z.quot n p=n/p := Int.tdiv_eq_ediv_of_nonneg hn
  have em : Z.quot m q=m/q := Int.tdiv_eq_ediv_of_nonneg hm
  rw[en,em] at h
  rw[em,min_eq_right h]
  exact Int.tdiv_eq_ediv_of_nonneg (Int.ediv_nonneg hm (by omega))

private noncomputable def canonical_gcd_int_entail_wit_2 : Prop :=
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= b_2) ” &&
  “ (b_2 <= 2000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 2000000) ” &&
  “ ((RCgcd (b_2) ((Z.rem a_2 b_2))) = (RCgcd (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((RCgcd (b_2) ((Z.rem a_2 b_2))) = (RCgcd (a) (b))) ” &&
  “ ((Z.rem a_2 b_2) <= 2000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ”
  &&  emp
)

theorem proof_of_gcd_int_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.gcd_int_entail_wit_2 := by
  change canonical_gcd_int_entail_wit_2
  unfold canonical_gcd_int_entail_wit_2
  right
  intro a b a_2 b_2 H1 H2 H3 H4 H5 H6 state hh
  have hlo : 0≤Z.rem a_2 b_2 := Int.tmod_nonneg b_2 H1
  have hhi : Z.rem a_2 b_2<b_2 := Int.tmod_lt_of_pos a_2 (by omega)
  have hb : Z.rem a_2 b_2≤2000000 := by omega
  exact ⟨(gcd_step a_2 b_2 H6).trans H5,hb,hlo,hh.2⟩

private noncomputable def canonical_gcd_int_return_wit_1 : Prop :=
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (RCgcd (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : ((0 : Int) <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (RCgcd (a) (b))) ”
  &&  emp
)

theorem proof_of_gcd_int_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.gcd_int_return_wit_1 := by
  change canonical_gcd_int_return_wit_1
  unfold canonical_gcd_int_return_wit_1
  right
  intro a b a_2 b_2 H1 H2 H3 H4 H5 H6 state hh
  rw[H6,gcd_finish a_2 H1] at H5
  exact ⟨H5,hh.2⟩

private noncomputable def canonical_solver_safety_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot n p)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ”
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot n p)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ”
)

theorem proof_of_solver_safety_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.solver_safety_wit_11 := by
  change canonical_solver_safety_wit_11
  unfold canonical_solver_safety_wit_11
  right
  intro n m p q ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  have hb:=quot_bound n p (p+q) (by omega) H9 (by omega)
  have hu : ans+Z.quot (Z.quot n p) (p+q)≤9223372036854775807 ∧ -9223372036854775808≤ans+Z.quot (Z.quot n p) (p+q) := by omega
  exact hu

private noncomputable def canonical_solver_safety_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot m q)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ”
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  ((( &( "lim" ) )) # Int |-> ((Z.quot m q)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
|--
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ”
)

theorem proof_of_solver_safety_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.solver_safety_wit_14 := by
  change canonical_solver_safety_wit_14
  unfold canonical_solver_safety_wit_14
  right
  intro n m p q ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  have hb:=quot_bound m q (p+q) (by omega) H12 (by omega)
  have hu : ans+Z.quot (Z.quot m q) (p+q)≤9223372036854775807 ∧ -9223372036854775808≤ans+Z.quot (Z.quot m q) (p+q) := by omega
  exact hu

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
(
forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 1415) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2000000 * ((1 - 1) * 1415))) ” &&
  “ (RCProgress n m 1 1 (0 : Int)) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) ,
  TT && emp 
|--
  “ (RCProgress n m 1 1 (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro n m H1 H2 H3 H4 state hh
  exact ⟨progress_initial n m,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH13 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= 1415) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= (2000000 * (((p + 1) - 1) * 1415))) ” &&
  “ (RCProgress n m (p + 1) 1 ans) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH13 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (RCProgress n m (p + 1) 1 ans) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro n m p q ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  exact ⟨progress_row n m p q ans H6 H9 H1 H13,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 1415) ” &&
  “ ((p * p) < n) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1415) ” &&
  “ ((0 : Int) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ” &&
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot n p) (p + q)))) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) < (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot n p) (p + q)))) ” &&
  “ ((ans + (Z.quot (Z.quot n p) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ ((0 : Int) <= (ans + (Z.quot (Z.quot n p) (p + q)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.solver_entail_wit_4_1 := by
  change canonical_solver_entail_wit_4_1
  unfold canonical_solver_entail_wit_4_1
  right
  intro n m p q ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  have hg : Z.gcd p q=1 := by change retval=Z.gcd p q at H3;omega
  have he:=coeff_left n m p q (by omega) (by omega) H9 H12 H1
  have hb:=quot_bound n p (p+q) (by omega) H9 (by omega)
  have hp:=progress_step n m p q ans H5 H7 H9 H12 hg H16
  rw[←he] at hp
  have hu : ans+Z.quot (Z.quot n p) (p+q)≤2000000*((p-1)*1415+(q+1-1)) := by omega
  have hl : 0≤ans+Z.quot (Z.quot n p) (p+q) := by omega
  exact ⟨hp,hu,hl,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 1415) ” &&
  “ ((p * p) < n) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1415) ” &&
  “ ((0 : Int) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ” &&
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot m q) (p + q)))) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((Z.quot n p) >= (Z.quot m q))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH16 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (RCProgress n m p (q + 1) (ans + (Z.quot (Z.quot m q) (p + q)))) ” &&
  “ ((ans + (Z.quot (Z.quot m q) (p + q))) <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ ((0 : Int) <= (ans + (Z.quot (Z.quot m q) (p + q)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.solver_entail_wit_4_2 := by
  change canonical_solver_entail_wit_4_2
  unfold canonical_solver_entail_wit_4_2
  right
  intro n m p q ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  have hg : Z.gcd p q=1 := by change retval=Z.gcd p q at H3;omega
  have he:=coeff_right n m p q (by omega) (by omega) H9 H12 H1
  have hb:=quot_bound m q (p+q) (by omega) H12 (by omega)
  have hp:=progress_step n m p q ans H5 H7 H9 H12 hg H16
  rw[←he] at hp
  have hu : ans+Z.quot (Z.quot m q) (p+q)≤2000000*((p-1)*1415+(q+1-1)) := by omega
  have hl : 0≤ans+Z.quot (Z.quot m q) (p+q) := by omega
  exact ⟨hp,hu,hl,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4_3 : Prop :=
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 2000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 2000000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 1415) ” &&
  “ ((p * p) < n) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 1415) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= (2000000 * (((p - 1) * 1415) + ((q + 1) - 1)))) ” &&
  “ (RCProgress n m p (q + 1) ans) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (q : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1) * 1415) + (q - 1))))) (PreH15 : (RCProgress n m p q ans)) ,
  TT && emp 
|--
  “ (RCProgress n m p (q + 1) ans) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.solver_entail_wit_4_3 := by
  change canonical_solver_entail_wit_4_3
  unfold canonical_solver_entail_wit_4_3
  right
  intro n m p q ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hg : Z.gcd p q≠1 := by change retval=Z.gcd p q at H2;omega
  exact ⟨progress_skip n m p q ans hg H15,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (n : Int) (m : Int) (p : Int) (ans : Int) ,
forall (PreH1 : ((p * p) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1) * 1415)))) (PreH10 : (RCProgress n m p 1 ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib.Spec  n m ans) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (p : Int) (ans : Int) ,
forall (PreH1 : ((p * p) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1) * 1415)))) (PreH10 : (RCProgress n m p 1 ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib.Spec  n m ans) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro n m p ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  exact ⟨progress_finish n m p ans H6 H1 H10,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_proof_manual
