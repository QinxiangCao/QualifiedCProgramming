import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem midpoint (lo hi : Int) (hl : 0≤lo) (hh : lo<hi) :
    (lo<lo+Z.quot (hi-lo+1) 2 ∧ lo+Z.quot (hi-lo+1) 2≤hi) ∧ 0<lo+Z.quot (hi-lo+1) 2 := by
  have he : Z.quot (hi-lo+1) 2=(hi-lo+1)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [he]
  omega

private theorem count_bound (x s m cnt : Int) (hm : 0≤m) (hc : LuxuryBlockPrefix x s m cnt) :
    cnt≤3*(s-1)+m := by
  unfold LuxuryBlockPrefix at hc
  rw [count_as_sum] at hc
  have hb:=SumLib.sum_Z_range_upper_bound 0 m (fun k=>if s*s+k*s≤x then (1:Int) else 0) 1 hm
    (fun k hk=>by dsimp only;split <;> omega)
  simp only [Int.sub_zero,Int.mul_one] at hb
  have he : (SumLib.sum (fun k : Int=>0≤k ∧ k<m) (fun k=>if s*s+k*s≤x then (1:Int) else 0))=
      SumLib.sum (fun k : Int=>0≤k ∧ k<m) (fun k=>@ite Int (s*s+k*s≤x) (Classical.propDecidable _) 1 0) := by
    apply SumLib.sum_Z_range_ext
    intro k hk
    by_cases h : s*s+k*s≤x <;> simp only [h,↓reduceIte]
  rw [he] at hb
  omega

private noncomputable def canonical_isqrt_safety_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

theorem proof_of_isqrt_safety_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.isqrt_safety_wit_3 := by
  change canonical_isqrt_safety_wit_3
  unfold canonical_isqrt_safety_wit_3
  right
  intro v lo hi H1 H2 H3 H4 H5 H6 H7 state hh
  have hm:=midpoint lo hi H4 H1
  have hp : lo+Z.quot (hi-lo+1) 2≤9223372036854775807 ∧ -9223372036854775808≤lo+Z.quot (hi-lo+1) 2 := by omega
  exact hp

private noncomputable def canonical_isqrt_safety_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((v ≠ (-9223372036854775808)) ∨ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (-1))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (0 : Int)) ”
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((v ≠ (-9223372036854775808)) ∨ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (-1))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (0 : Int)) ”
)

theorem proof_of_isqrt_safety_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.isqrt_safety_wit_9 := by
  change canonical_isqrt_safety_wit_9
  unfold canonical_isqrt_safety_wit_9
  right
  intro v lo hi H1 H2 H3 H4 H5 H6 H7 state hh
  have hm:=midpoint lo hi H4 H1
  have hp : (v≠-9223372036854775808 ∨ lo+Z.quot (hi-lo+1) 2≠-1) ∧ lo+Z.quot (hi-lo+1) 2≠0 := by omega
  exact hp

private noncomputable def canonical_isqrt_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
)

theorem proof_of_isqrt_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.isqrt_safety_wit_10 := by
  change canonical_isqrt_safety_wit_10
  unfold canonical_isqrt_safety_wit_10
  right
  intro v lo hi H1 H2 H3 H4 H5 H6 H7 H8 state hh
  have hm:=midpoint lo hi H5 H2
  have hp : lo+Z.quot (hi-lo+1) 2-1≤9223372036854775807 ∧ -9223372036854775808≤lo+Z.quot (hi-lo+1) 2-1 := by omega
  exact hp

private noncomputable def canonical_isqrt_entail_wit_1 : Prop :=
(
forall (v : Int) ,
forall (PreH1 : ((0 : Int) <= v)) (PreH2 : (v <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000000000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2000000000) ” &&
  “ (2000000000 <= 2000000000) ” &&
  “ (SqrtSearchBounds v (0 : Int) 2000000000) ”
  &&  emp
) ∨
(
forall (v : Int) ,
forall (PreH1 : ((0 : Int) <= v)) (PreH2 : (v <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (SqrtSearchBounds v (0 : Int) 2000000000) ”
  &&  emp
)

theorem proof_of_isqrt_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.isqrt_entail_wit_1 := by
  change canonical_isqrt_entail_wit_1
  unfold canonical_isqrt_entail_wit_1
  right
  intro v H1 H2 state hh
  have hp : SqrtSearchBounds v 0 2000000000 := by constructor <;> nlinarith
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_isqrt_entail_wit_2_1 : Prop :=
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000000000000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi <= 2000000000) ” &&
  “ (SqrtSearchBounds v (lo + (Z.quot ((hi - lo) + 1) 2)) hi) ”
  &&  emp
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ (SqrtSearchBounds v (lo + (Z.quot ((hi - lo) + 1) 2)) hi) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
  &&  emp
)

theorem proof_of_isqrt_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.isqrt_entail_wit_2_1 := by
  change canonical_isqrt_entail_wit_2_1
  unfold canonical_isqrt_entail_wit_2_1
  right
  intro v lo hi H1 H2 H3 H4 H5 H6 H7 H8 state hh
  have hm:=midpoint lo hi H5 H2
  have hs:=quotient_square_le v (lo+Z.quot (hi-lo+1) 2) H3 hm.2 H1
  exact ⟨⟨hs,H8.2⟩,hm.1.2,hm.2.le,hh.2⟩

private noncomputable def canonical_isqrt_entail_wit_2_2 : Prop :=
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000000000000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000) ” &&
  “ (SqrtSearchBounds v lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
  &&  emp
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ (SqrtSearchBounds v lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
  &&  emp
)

theorem proof_of_isqrt_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.isqrt_entail_wit_2_2 := by
  change canonical_isqrt_entail_wit_2_2
  unfold canonical_isqrt_entail_wit_2_2
  right
  intro v lo hi H1 H2 H3 H4 H5 H6 H7 H8 state hh
  have hm:=midpoint lo hi H5 H2
  have hs:=quotient_square_gt v (lo+Z.quot (hi-lo+1) 2) H3 hm.2 H1
  have hp : SqrtSearchBounds v lo (lo+Z.quot (hi-lo+1) 2-1) := by
    refine ⟨H8.1,?_⟩
    rw [show lo+Z.quot (hi-lo+1) 2-1+1=lo+Z.quot (hi-lo+1) 2 by omega]
    exact hs
  have hb : lo+Z.quot (hi-lo+1) 2-1≤2000000000 ∧ lo≤lo+Z.quot (hi-lo+1) 2-1 := by omega
  exact ⟨hp,hb.1,hb.2,hh.2⟩

private noncomputable def canonical_isqrt_return_wit_1 : Prop :=
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ (ISqrtSpec v lo) ”
  &&  emp
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ (ISqrtSpec v lo) ”
  &&  emp
)

theorem proof_of_isqrt_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.isqrt_return_wit_1 := by
  change canonical_isqrt_return_wit_1
  unfold canonical_isqrt_return_wit_1
  right
  intro v lo hi H1 H2 H3 H4 H5 H6 H7 state hh
  have he : hi=lo := by omega
  rw [he] at H7
  exact ⟨⟨H4,H7⟩,hh.2⟩

private noncomputable def canonical_count_upto_safety_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((3 * (retval - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (3 * (retval - 1))) ”
) ∨
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((3 * (retval - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (3 * (retval - 1))) ”
)

theorem proof_of_count_upto_safety_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.count_upto_safety_wit_3 := by
  change canonical_count_upto_safety_wit_3
  unfold canonical_count_upto_safety_wit_3
  right
  intro x retval H1 H2 H3 H4 state hh
  have hb:=root_range x retval (by omega) H4 H1
  have hp : 3*(retval-1)≤9223372036854775807 ∧ -9223372036854775808≤3*(retval-1) := by omega
  exact hp

private noncomputable def canonical_count_upto_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval - 1)) ”
) ∨
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval - 1)) ”
)

theorem proof_of_count_upto_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.count_upto_safety_wit_4 := by
  change canonical_count_upto_safety_wit_4
  unfold canonical_count_upto_safety_wit_4
  right
  intro x retval H1 H2 H3 H4 state hh
  have hb:=root_range x retval (by omega) H4 H1
  have hp : retval-1≤9223372036854775807 ∧ -9223372036854775808≤retval-1 := by omega
  exact hp

private noncomputable def canonical_count_upto_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "base" ) )) # Int64 |->_)
  ** ((( &( "cnt" ) )) # Int64 |-> ((3 * (retval - 1))))
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval * retval)) ”
) ∨
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "base" ) )) # Int64 |->_)
  ** ((( &( "cnt" ) )) # Int64 |-> ((3 * (retval - 1))))
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval * retval)) ”
)

theorem proof_of_count_upto_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.count_upto_safety_wit_7 := by
  change canonical_count_upto_safety_wit_7
  unfold canonical_count_upto_safety_wit_7
  right
  intro x retval H1 H2 H3 H4 state hh
  have hu:=H1.2.1
  have hl:=mul_self_nonneg retval
  have hp : retval*retval≤9223372036854775807 ∧ -9223372036854775808≤retval*retval := by omega
  exact hp

private noncomputable def canonical_count_upto_entail_wit_1 : Prop :=
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 1000000000) ” &&
  “ (ISqrtSpec x retval) ” &&
  “ ((retval * retval) = (retval * retval)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ ((0 : Int) <= (3 * (retval - 1))) ” &&
  “ ((3 * (retval - 1)) <= (3 * retval)) ” &&
  “ ((3 * (retval - 1)) <= 3000000000) ” &&
  “ (LuxuryBlockPrefix x retval (0 : Int) (3 * (retval - 1))) ”
  &&  emp
) ∨
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (LuxuryBlockPrefix x retval (0 : Int) (3 * (retval - 1))) ” &&
  “ ((3 * (retval - 1)) <= 3000000000) ” &&
  “ ((0 : Int) <= (3 * (retval - 1))) ” &&
  “ (retval <= 1000000000) ” &&
  “ (1 <= retval) ”
  &&  emp
)

theorem proof_of_count_upto_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.count_upto_entail_wit_1 := by
  change canonical_count_upto_entail_wit_1
  unfold canonical_count_upto_entail_wit_1
  right
  intro x retval H1 H2 H3 H4 state hh
  have hb:=root_range x retval (by omega) H4 H1
  have ht : 3*(retval-1)≤3000000000 ∧ 0≤3*(retval-1) := by omega
  exact ⟨block_zero x retval,ht.1,ht.2,hb.2,hb.1,hh.2⟩

private noncomputable def canonical_count_upto_entail_wit_2_1 : Prop :=
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (1 <= s) ” &&
  “ (s <= 1000000000) ” &&
  “ (ISqrtSpec x s) ” &&
  “ (base = (s * s)) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= 3) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= (3 * s)) ” &&
  “ ((cnt + 1) <= 3000000000) ” &&
  “ (LuxuryBlockPrefix x s (m + 1) (cnt + 1)) ”
  &&  emp
) ∨
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (LuxuryBlockPrefix x s (m + 1) (cnt + 1)) ” &&
  “ ((cnt + 1) <= 3000000000) ” &&
  “ ((cnt + 1) <= (3 * s)) ”
  &&  emp
)

theorem proof_of_count_upto_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.count_upto_entail_wit_2_1 := by
  change canonical_count_upto_entail_wit_2_1
  unfold canonical_count_upto_entail_wit_2_1
  right
  intro x s base m cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have hs:=block_step x s m cnt H9 H14
  have hb:=count_bound x s m cnt H9 H14
  rw [if_pos (by omega)] at hs
  have hu : cnt+1≤3000000000 ∧ cnt+1≤3*s := by omega
  exact ⟨hs,hu.1,hu.2,hh.2⟩

private noncomputable def canonical_count_upto_entail_wit_2_2 : Prop :=
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) > x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (1 <= s) ” &&
  “ (s <= 1000000000) ” &&
  “ (ISqrtSpec x s) ” &&
  “ (base = (s * s)) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= 3) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (3 * s)) ” &&
  “ (cnt <= 3000000000) ” &&
  “ (LuxuryBlockPrefix x s (m + 1) cnt) ”
  &&  emp
) ∨
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) > x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (LuxuryBlockPrefix x s (m + 1) cnt) ”
  &&  emp
)

theorem proof_of_count_upto_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.count_upto_entail_wit_2_2 := by
  change canonical_count_upto_entail_wit_2_2
  unfold canonical_count_upto_entail_wit_2_2
  right
  intro x s base m cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have hs:=block_step x s m cnt H9 H14
  rw [if_neg (by omega),Int.add_zero] at hs
  exact ⟨hs,hh.2⟩

private noncomputable def canonical_count_upto_return_wit_1 : Prop :=
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (m >= 3)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (1 <= s)) (PreH5 : (s <= 1000000000)) (PreH6 : (ISqrtSpec x s)) (PreH7 : (base = (s * s))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 3)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= (3 * s))) (PreH12 : (cnt <= 3000000000)) (PreH13 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 3000000000) ” &&
  “ (LuxuryCountUpto x cnt) ”
  &&  emp
) ∨
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (m >= 3)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (1 <= s)) (PreH5 : (s <= 1000000000)) (PreH6 : (ISqrtSpec x s)) (PreH7 : (base = (s * s))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 3)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= (3 * s))) (PreH12 : (cnt <= 3000000000)) (PreH13 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (LuxuryCountUpto x cnt) ”
  &&  emp
)

theorem proof_of_count_upto_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.count_upto_return_wit_1 := by
  change canonical_count_upto_return_wit_1
  unfold canonical_count_upto_return_wit_1
  right
  intro x s base m cnt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have he : m=3 := by omega
  rw [he] at H13
  exact ⟨block_complete x s cnt H2 H6 H13,hh.2⟩

private noncomputable def canonical_count_upto_return_wit_2 : Prop :=
(
forall (x : Int) ,
forall (PreH1 : (x <= (0 : Int))) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3000000000) ” &&
  “ (LuxuryCountUpto x (0 : Int)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x <= (0 : Int))) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (LuxuryCountUpto x (0 : Int)) ”
  &&  emp
)

theorem proof_of_count_upto_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.count_upto_return_wit_2 := by
  change canonical_count_upto_return_wit_2
  unfold canonical_count_upto_return_wit_2
  right
  intro x H1 H2 H3 state hh
  exact ⟨count_zero x H1,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 3000000000)) (PreH3 : (LuxuryCountUpto (l - 1) retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 3000000000)) (PreH6 : (LuxuryCountUpto r retval)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib.Spec  l r (retval - retval_2)) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 3000000000)) (PreH3 : (LuxuryCountUpto (l - 1) retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 3000000000)) (PreH6 : (LuxuryCountUpto r retval)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib.Spec  l r (retval - retval_2)) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro l r retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 state hh
  exact ⟨interval_spec l r retval_2 retval H7 H8 H3 H6,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_proof_manual
