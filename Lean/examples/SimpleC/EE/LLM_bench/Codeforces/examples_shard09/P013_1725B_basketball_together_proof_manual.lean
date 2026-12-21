import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem need_bounds (D p:Int) (hd:0≤D) (hp:1≤p) : 1≤TeamNeed D p ∧ TeamNeed D p≤D+1 := by
  have hq:=Int.ediv_nonneg hd (by omega : 0≤p)
  have hr:=Int.emod_nonneg D (by omega : p≠0)
  have he:=Int.mul_ediv_add_emod D p
  unfold TeamNeed
  constructor
  · omega
  · nlinarith [mul_nonneg hq (show 0≤p-1 by omega)]
private theorem quot_need (D p:Int) (hd:0≤D) : Z.quot D p+1=TeamNeed D p := by
  have he:Z.quot D p=D/p := Int.tdiv_eq_ediv_of_nonneg hd
  rw[he];rfl

private noncomputable def canonical_solver_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (naive_C_Rules.IntArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ (((Z.quot d (Znth i sorted (0 : Int))) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot d (Znth i sorted (0 : Int))) + 1)) ”
) ∨
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (naive_C_Rules.IntArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ (((Z.quot d (Znth i sorted (0 : Int))) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot d (Znth i sorted (0 : Int))) + 1)) ”
)

theorem proof_of_solver_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal.solver_safety_wit_4 := by
  change canonical_solver_safety_wit_4
  unfold canonical_solver_safety_wit_4
  right
  intro powers p n d sorted i wins used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hp:=(H7 i ⟨H10,H1⟩).1
  have hb:=need_bounds d (Znth i sorted 0) (by omega) hp
  rw[quot_need d (Znth i sorted 0) (by omega)]
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (naive_C_Rules.IntArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”
) ∨
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (naive_C_Rules.IntArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”
)

theorem proof_of_solver_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal.solver_safety_wit_7 := by
  change canonical_solver_safety_wit_7
  unfold canonical_solver_safety_wit_7
  right
  intro powers p n d sorted i wins used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hp:=(H7 i ⟨H10,H1⟩).1
  have hb:=need_bounds d (Znth i sorted 0) (by omega) hp
  rw[quot_need d (Znth i sorted 0) (by omega)]
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  (naive_C_Rules.IntArray.full p n l1)
|--
  EX sorted : (List Int),
  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation powers sorted) ” &&
  “ ( AUXLib.mono_noninc  sorted) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (BasketballGreedyPrefix sorted d (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full p n sorted)
) ∨
(
forall (powers : (List Int)) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  TT && emp 
|--
  “ (BasketballGreedyPrefix l1 d (0 : Int) (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro powers n d l1 H1 H2 H3 H4 H5 H6 H7 H8 state hh
  have hl:Zlength l1=n := by
    have he:Zlength powers=Zlength l1 := congrArg Int.ofNat H1.length_eq
    omega
  have hb:=permutation_bounds powers l1 1 1000000000 H1 (fun j hj=>H7 j (by omega))
  exact ⟨prefix_zero l1 d,(fun j hj=>hb j (by omega)),hl,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) > n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (naive_C_Rules.IntArray.full p n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation powers sorted_2) ” &&
  “ ( AUXLib.mono_noninc  sorted_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (wins = i) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (((Z.quot d (Znth i sorted (0 : Int))) + 1) = ((Z.quot d ((@Znth Int) (i) (sorted_2) ((0 : Int)))) + 1)) ” &&
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) > n) ” &&
  “ (BasketballGreedyPrefix sorted_2 d i used) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers wins) ”
  &&  (naive_C_Rules.IntArray.full p n sorted_2)
) ∨
(
forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) > n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers i) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro powers n d sorted i wins used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  rw[quot_need d (Znth i sorted 0) (by omega)] at H1
  exact ⟨cutoff_spec powers sorted d n i used H5 H7 H3 (fun j hj=>(H8 j hj).1) H9 H10 ⟨H11,H2⟩ H16 H15 H1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (naive_C_Rules.IntArray.full p n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation powers sorted_2) ” &&
  “ ( AUXLib.mono_noninc  sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((wins + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ” &&
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n) ” &&
  “ (BasketballGreedyPrefix sorted_2 d (i + 1) (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”
  &&  (naive_C_Rules.IntArray.full p n sorted_2)
) ∨
(
forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  TT && emp 
|--
  “ (BasketballGreedyPrefix sorted d (i + 1) (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ” &&
  “ ((0 : Int) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro powers n d sorted i wins used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  rw[quot_need d (Znth i sorted 0) (by omega)]
  have hp:=(H8 i ⟨H11,H2⟩).1
  have hb:=need_positive d (Znth i sorted 0) (by omega) (by omega)
  have hs:BasketballGreedyPrefix sorted d (i+1) (used+TeamNeed d (Znth i sorted 0)) := by
    change _=NeedPrefix sorted d (i+1)
    rw[prefix_step sorted d i ⟨H11,by omega⟩,←H16]
  exact ⟨hs,(by change 0≤_;omega),hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (naive_C_Rules.IntArray.full p n sorted)
|--
  EX p_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers wins) ” &&
  “ (Permutation powers p_after) ”
  &&  (naive_C_Rules.IntArray.full p n p_after)
) ∨
(
forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers i) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro powers n d sorted i wins used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have he:i=n := by omega
  rw[he] at H15 ⊢
  exact ⟨complete_spec powers sorted d n used H4 H6 H2 (fun j hj=>(H7 j hj).1) H8 H9 H15 H14,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_proof_manual
