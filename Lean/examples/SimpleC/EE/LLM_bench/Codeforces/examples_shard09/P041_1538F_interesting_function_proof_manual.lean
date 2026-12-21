import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_changed_upto_safety_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + (Z.quot x p)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot x p))) ”
) ∨
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + (Z.quot x p)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot x p))) ”
)

theorem proof_of_changed_upto_safety_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_goal.changed_upto_safety_wit_5 := by
  change canonical_changed_upto_safety_wit_5
  unfold canonical_changed_upto_safety_wit_5
  right
  intro x p total H1 H2 H3 H4 H5 H6 H7 H8 state hh
  have hq:Z.quot x p=x/p := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq]
  have hs:=prefix_step x p total ⟨H2,H3⟩ ⟨H4,H1⟩ H8
  have hn:=Int.ediv_nonneg (by omega : 0≤x) (by omega : 0≤p)
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_changed_upto_entail_wit_1 : Prop :=
(
forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 10000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1111111111) ” &&
  “ (DecimalPlacePrefix x 1 (0 : Int)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ (DecimalPlacePrefix x 1 (0 : Int)) ”
  &&  emp
)

theorem proof_of_changed_upto_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_goal.changed_upto_entail_wit_1 := by
  change canonical_changed_upto_entail_wit_1
  unfold canonical_changed_upto_entail_wit_1
  right
  intro x H1 H2 state hh
  exact ⟨prefix_initial x,hh.2⟩

private noncomputable def canonical_changed_upto_entail_wit_2 : Prop :=
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (1 <= (p * 10)) ” &&
  “ ((p * 10) <= 10000000000) ” &&
  “ ((0 : Int) <= (total + (Z.quot x p))) ” &&
  “ ((total + (Z.quot x p)) <= 1111111111) ” &&
  “ (DecimalPlacePrefix x (p * 10) (total + (Z.quot x p))) ”
  &&  emp
) ∨
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p <= x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  TT && emp 
|--
  “ (DecimalPlacePrefix x (p * 10) (total + (Z.quot x p))) ” &&
  “ ((total + (Z.quot x p)) <= 1111111111) ” &&
  “ ((0 : Int) <= (total + (Z.quot x p))) ”
  &&  emp
)

theorem proof_of_changed_upto_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_goal.changed_upto_entail_wit_2 := by
  change canonical_changed_upto_entail_wit_2
  unfold canonical_changed_upto_entail_wit_2
  right
  intro x p total H1 H2 H3 H4 H5 H6 H7 H8 state hh
  have hq:Z.quot x p=x/p := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hq]
  have hs:=prefix_step x p total ⟨H2,H3⟩ ⟨H4,H1⟩ H8
  have hn:=Int.ediv_nonneg (by omega : 0≤x) (by omega : 0≤p)
  exact ⟨hs.1,hs.2,(by change 0≤total+x/p;omega),hh.2⟩

private noncomputable def canonical_changed_upto_return_wit_1 : Prop :=
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p > x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  TT && emp 
|--
  “ ((0 : Int) <= total) ” &&
  “ (total <= 1111111111) ” &&
  “ (DecimalPrefixTotal x total) ”
  &&  emp
) ∨
(
forall (x : Int) (p : Int) (total : Int) ,
forall (PreH1 : (p > x)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000)) (PreH4 : (1 <= p)) (PreH5 : (p <= 10000000000)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 1111111111)) (PreH8 : (DecimalPlacePrefix x p total)) ,
  TT && emp 
|--
  “ (DecimalPrefixTotal x total) ”
  &&  emp
)

theorem proof_of_changed_upto_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_goal.changed_upto_return_wit_1 := by
  change canonical_changed_upto_return_wit_1
  unfold canonical_changed_upto_return_wit_1
  right
  intro x p total H1 H2 H3 H4 H5 H6 H7 H8 state hh
  exact ⟨⟨p,H1,H8⟩,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval)) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib.Spec  l r (retval - retval_2)) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1111111111)) (PreH3 : (DecimalPrefixTotal l retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 1111111111)) (PreH6 : (DecimalPrefixTotal r retval)) (PreH7 : (1 <= l)) (PreH8 : (l < r)) (PreH9 : (r <= 1000000000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib.Spec  l r (retval - retval_2)) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro l r retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 state hh
  have hr:=prefix_total r retval (by omega) H6
  have hl:=prefix_total l retval_2 (by omega) H3
  rw[hr,hl]
  exact ⟨interval_spec l r H7 (by omega),hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_proof_manual
