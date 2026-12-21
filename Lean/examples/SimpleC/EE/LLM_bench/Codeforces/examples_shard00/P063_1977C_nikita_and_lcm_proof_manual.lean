import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_gcdll_entail_wit_2 : Prop :=
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 <= b_2) ” &&
  “ (b_2 <= 1000000001) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((GcdValue (b_2) ((Z.rem a_2 b_2))) = (GcdValue (a) (b))) ” &&
  “ ((Z.rem a_2 b_2) <= 1000000000) ” &&
  “ ((0 : Int) <= (Z.rem a_2 b_2)) ”
  &&  emp
)


theorem proof_of_gcdll_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.gcdll_entail_wit_2 := by
  change canonical_gcdll_entail_wit_2
  unfold canonical_gcdll_entail_wit_2
  right
  intro a b a_2 b_2 H1 H2 H3 H4 H5 H6
  have hg:=gcd_step a_2 b_2 (by omega)
  have hrem:0≤Z.rem a_2 b_2 ∧ Z.rem a_2 b_2<b_2 := by
    rw[rem_eq_mod a_2 b_2 (by omega)]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  intro state hh
  exact ⟨hg.trans H5,by change _≤1000000000;omega,hrem.1,hh.2⟩

private noncomputable def canonical_gcdll_return_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (a_2 : Int) (b_2 : Int) ,
forall (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000001)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
)


theorem proof_of_gcdll_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.gcdll_return_wit_1 := by
  change canonical_gcdll_return_wit_1
  unfold canonical_gcdll_return_wit_1
  right
  intro a b a_2 b_2 H1 H2 H3 H4 H5 H6
  rw[H6,gcd_zero a_2 (by omega)] at H5
  intro state hh
  exact ⟨H5,hh.2⟩

private noncomputable def canonical_lcm_cap_safety_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) <= (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ (((Z.quot a g) * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot a g) * b)) ”
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) <= (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "b" ) )) # Int64 |-> (b))
  ** ((( &( "cap" ) )) # Int64 |-> (cap))
  ** ((( &( "g" ) )) # Int64 |-> (g))
|--
  “ (((Z.quot a g) * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot a g) * b)) ”
)


theorem proof_of_lcm_cap_safety_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.lcm_cap_safety_wit_5 := by
  change canonical_lcm_cap_safety_wit_5
  unfold canonical_lcm_cap_safety_wit_5
  right
  intro a b cap g H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  rw[quot_eq_div a g (by omega)]
  have hlo:0≤a/g:=Int.ediv_nonneg (by omega) (by omega)
  have hhi:=Int.ediv_le_self g (by omega:0≤a)
  have hprod:=mul_le_mul_of_nonneg_right hhi (by omega:0≤b)
  have hbound:a*b≤1000000001*1000000000:=mul_le_mul (by omega) (by omega) (by omega) (by omega)
  intro state hh
  constructor <;> change _≤_ <;> nlinarith

private noncomputable def canonical_lcm_cap_entail_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (cap : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) ,
  TT && emp 
|--
  “ (1 <= cap) ” &&
  “ (cap <= 1000000000) ” &&
  “ (1 <= a) ” &&
  “ (a <= (cap + 1)) ” &&
  “ (1 <= b) ” &&
  “ (b <= cap) ” &&
  “ (retval = (GcdValue (a) (b))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= b) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (retval : Int) ,
forall (PreH1 : (retval = (GcdValue (a) (b)))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) ,
  TT && emp 
|--
  “ (retval <= b) ” &&
  “ (1 <= retval) ”
  &&  emp
)


theorem proof_of_lcm_cap_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.lcm_cap_entail_wit_1 := by
  change canonical_lcm_cap_entail_wit_1
  unfold canonical_lcm_cap_entail_wit_1
  right
  intro a b cap retval H1 H2 H3 H4 H5 H6 H7
  have hb:=gcd_bounds a b H4 H6
  intro state hh
  exact ⟨by change retval≤b;omega,by change 1≤retval;omega,hh.2⟩

private noncomputable def canonical_lcm_cap_return_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) > cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  TT && emp 
|--
  “ (1 <= (cap + 1)) ” &&
  “ ((cap + 1) <= (cap + 1)) ” &&
  “ (LcmCapValue a b cap (cap + 1)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) > cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  TT && emp 
|--
  “ (LcmCapValue a b cap (cap + 1)) ”
  &&  emp
)


theorem proof_of_lcm_cap_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.lcm_cap_return_wit_1 := by
  change canonical_lcm_cap_return_wit_1
  unfold canonical_lcm_cap_return_wit_1
  right
  intro a b cap g H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have he:=lcm_quotient a b H5 H7
  rw[←H9] at he
  intro state hh
  exact ⟨by unfold LcmCapValue;rw[if_neg (by omega)];rfl,hh.2⟩

private noncomputable def canonical_lcm_cap_return_wit_2 : Prop :=
  (
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) <= cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  TT && emp 
|--
  “ (1 <= ((Z.quot a g) * b)) ” &&
  “ (((Z.quot a g) * b) <= (cap + 1)) ” &&
  “ (LcmCapValue a b cap ((Z.quot a g) * b)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : (((Z.quot a g) * b) <= cap)) (PreH2 : ((Z.quot a g) <= (Z.quot cap b))) (PreH3 : (1 <= cap)) (PreH4 : (cap <= 1000000000)) (PreH5 : (1 <= a)) (PreH6 : (a <= (cap + 1))) (PreH7 : (1 <= b)) (PreH8 : (b <= cap)) (PreH9 : (g = (GcdValue (a) (b)))) (PreH10 : (1 <= g)) (PreH11 : (g <= b)) ,
  TT && emp 
|--
  “ (LcmCapValue a b cap ((Z.quot a g) * b)) ” &&
  “ (1 <= ((Z.quot a g) * b)) ”
  &&  emp
)


theorem proof_of_lcm_cap_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.lcm_cap_return_wit_2 := by
  change canonical_lcm_cap_return_wit_2
  unfold canonical_lcm_cap_return_wit_2
  right
  intro a b cap g H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have he:=lcm_quotient a b H5 H7
  rw[←H9] at he
  have hp:=lcm_positive a b H5 H7
  intro state hh
  exact ⟨by unfold LcmCapValue;rw[if_pos (by omega)];exact he.symm,by change 1≤_;omega,hh.2⟩

private noncomputable def canonical_lcm_cap_return_wit_3 : Prop :=
  (
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) > (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  TT && emp 
|--
  “ (1 <= (cap + 1)) ” &&
  “ ((cap + 1) <= (cap + 1)) ” &&
  “ (LcmCapValue a b cap (cap + 1)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (cap : Int) (g : Int) ,
forall (PreH1 : ((Z.quot a g) > (Z.quot cap b))) (PreH2 : (1 <= cap)) (PreH3 : (cap <= 1000000000)) (PreH4 : (1 <= a)) (PreH5 : (a <= (cap + 1))) (PreH6 : (1 <= b)) (PreH7 : (b <= cap)) (PreH8 : (g = (GcdValue (a) (b)))) (PreH9 : (1 <= g)) (PreH10 : (g <= b)) ,
  TT && emp 
|--
  “ (LcmCapValue a b cap (cap + 1)) ”
  &&  emp
)


theorem proof_of_lcm_cap_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.lcm_cap_return_wit_3 := by
  change canonical_lcm_cap_return_wit_3
  unfold canonical_lcm_cap_return_wit_3
  right
  intro a b cap g H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have he:=lcm_quotient a b H4 H6
  rw[←H8] at he
  rw[quot_eq_div a g (by omega),quot_eq_div cap b (by omega)] at H1
  have hgt:cap<(a/g)*b:=(Int.ediv_lt_iff_lt_mul (by omega:0<b)).mp H1
  rw[quot_eq_div a g (by omega)] at he
  intro state hh
  exact ⟨by unfold LcmCapValue;rw[if_neg (by omega)];rfl,hh.2⟩

private noncomputable def canonical_cmp_int_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ (CompareResult vx vy ((0 : Int) - (0 : Int))) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy ((0 : Int) - (0 : Int))) ”
  &&  emp
)


theorem proof_of_cmp_int_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.cmp_int_return_wit_1 := by
  change canonical_cmp_int_return_wit_1
  unfold canonical_cmp_int_return_wit_1
  right
  intro vx vy H1 H2
  intro state hh
  exact ⟨Or.inr (Or.inr ⟨by omega,rfl⟩),hh.2⟩

private noncomputable def canonical_cmp_int_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ (CompareResult vx vy ((0 : Int) - 1)) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy ((0 : Int) - 1)) ”
  &&  emp
)


theorem proof_of_cmp_int_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.cmp_int_return_wit_2 := by
  change canonical_cmp_int_return_wit_2
  unfold canonical_cmp_int_return_wit_2
  right
  intro vx vy H1 H2
  intro state hh
  exact ⟨Or.inr (Or.inl ⟨H1,rfl⟩),hh.2⟩

private noncomputable def canonical_cmp_int_return_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
|--
  “ (CompareResult vx vy (1 - (0 : Int))) ”
  &&  ((x) # Int |-> (vx))
  ** ((y) # Int |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy (1 - (0 : Int))) ”
  &&  emp
)


theorem proof_of_cmp_int_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.cmp_int_return_wit_3 := by
  change canonical_cmp_int_return_wit_3
  unfold canonical_cmp_int_return_wit_3
  right
  intro vx vy H1 H2
  intro state hh
  exact ⟨Or.inl ⟨H2,rfl⟩,hh.2⟩

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_1 := by
  LLM_pre_process (omega)
  Exists input_values
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> first
      | assumption
      | rfl
      | exact True.intro
      | omega
      | intro k hk; exact PreH3 k (by omega)

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.undef_full retval n)
  ** (intArray.full input n original)
|--
  EX copied : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (CopyMaxState original copied (0 : Int) (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.seg retval (0 : Int) (0 : Int) copied)
  ** (intArray.undef_seg retval (0 : Int) n)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (original = input_values)) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CopyMaxState input_values (@List.nil Int) (0 : Int) (0 : Int)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro input_values n original retval H1 H2 H3 H4 H5 H6
  intro state hh
  exact ⟨copy_initial input_values,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
|--
  EX copied_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= 1000000000) ” &&
  “ (CopyMaxState original copied_2 (i + 1) (Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.seg a (0 : Int) (i + 1) copied_2)
  ** (intArray.undef_seg a (i + 1) n)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) > mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CopyMaxState input_values (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (i + 1) (Znth (i - (0 : Int)) (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= 1000000000) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_3_1 := by
  change canonical_solver_entail_wit_3_1
  unfold canonical_solver_entail_wit_3_1
  right
  intro input_values n original retval copied a i mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  subst input_values
  have hi:0≤i ∧ i<Zlength original:=by omega
  have hr:=copy_last_read original copied i mx hi H12
  rw[hr] at H1 ⊢
  intro state hh
  exact ⟨copy_high original copied i mx hi H12 H1,(H7 i (by omega)).2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.seg a (0 : Int) (i + 1) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.full input n original)
|--
  EX copied_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied_2 (i + 1) mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.seg a (0 : Int) (i + 1) copied_2)
  ** (intArray.undef_seg a (i + 1) n)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (retval : Int) (copied : (List Int)) (a : Int) (i : Int) (mx : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) (copied ++ ((Znth i original (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= mx)) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= mx)) (PreH11 : (mx <= 1000000000)) (PreH12 : (CopyMaxState original copied i mx)) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (original = input_values)) (PreH15 : (n = ((@Zlength Int) (original)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CopyMaxState input_values (copied ++ ((Znth i input_values (0 : Int)) :: (@List.nil Int))) (i + 1) mx) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_3_2 := by
  change canonical_solver_entail_wit_3_2
  unfold canonical_solver_entail_wit_3_2
  right
  intro input_values n original retval copied a i mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  subst input_values
  have hi:0≤i ∧ i<Zlength original:=by omega
  have hr:=copy_last_read original copied i mx hi H12
  rw[hr] at H1
  intro state hh
  exact ⟨copy_low original copied i mx hi H12 (H7 i (by omega)).1 H1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a n copied)
  ** (intArray.full input n original)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (mx + 1)) ” &&
  “ (CopyMaxState original copied n mx) ” &&
  “ (LcmPrefixState copied (0 : Int) mx 1) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a n copied)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (LcmPrefixState copied (0 : Int) mx 1) ” &&
  “ (CopyMaxState input_values copied n mx) ” &&
  “ (1 <= mx) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (copied)) = n) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro input_values n original copied finished_i retval a mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  subst input_values
  have he:finished_i=n:=by omega
  rw[he] at H11
  have hc:=copy_complete original copied n mx H3 H4 H11 (fun i hi=>(H6 i hi).1)
  intro state hh
  exact ⟨prefix_initial copied mx hc.2.1,H11,hc.2.1,by rw[hc.1];exact H6,by change Zlength copied=n;rw[hc.1];exact H3.symm,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1))) (PreH3 : (LcmCapValue all (Znth i copied (0 : Int)) mx_2 retval_2)) (PreH4 : (i < n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** (intArray.full input n original)
|--
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval_2 <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied (i + 1) mx_2 retval_2) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_2 n copied)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (mx_2 + 1))) (PreH3 : (LcmCapValue all (Znth i copied (0 : Int)) mx_2 retval_2)) (PreH4 : (i < n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (LcmPrefixState copied (i + 1) mx_2 retval_2) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro input_values n original copied finished_i retval a mx a_3 cap i a_2 retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  intro state hh
  exact ⟨prefix_step copied i cap a_2 retval_2 H14 H12 (H11 i (by omega)).1 H19 H3,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all ≠ mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1))) (PreH16 : (CopyMaxState original copied n mx_2)) (PreH17 : (LcmPrefixState copied i mx_2 all)) (PreH18 : (finished_i >= n)) (PreH19 : (a ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : ((0 : Int) <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx)) (PreH29 : (retval ≠ (0 : Int))) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_2 n copied)
|--
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ (all ≠ mx_2) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied n mx_2 all) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original n) ” &&
  “ (all ≠ mx_2) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= mx_2) ” &&
  “ (mx_2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (mx_2 + 1)) ” &&
  “ (CopyMaxState original copied n mx_2) ” &&
  “ (LcmPrefixState copied i mx_2 all) ” &&
  “ (finished_i >= n) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= finished_i) ” &&
  “ (finished_i <= n) ” &&
  “ ((0 : Int) <= mx) ” &&
  “ (mx <= 1000000000) ” &&
  “ (CopyMaxState original copied finished_i mx) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
  ** (intArray.full a_2 n copied)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all ≠ mx_2)) (PreH2 : (i >= n)) (PreH3 : (a_2 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH10 : (1 <= mx_2)) (PreH11 : (mx_2 <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= all)) (PreH15 : (all <= (mx_2 + 1))) (PreH16 : (CopyMaxState original copied n mx_2)) (PreH17 : (LcmPrefixState copied i mx_2 all)) (PreH18 : (finished_i >= n)) (PreH19 : (a ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= finished_i)) (PreH25 : (finished_i <= n)) (PreH26 : ((0 : Int) <= mx)) (PreH27 : (mx <= 1000000000)) (PreH28 : (CopyMaxState original copied finished_i mx)) (PreH29 : (retval ≠ (0 : Int))) (PreH30 : (original = input_values)) (PreH31 : (n = ((@Zlength Int) (original)))) (PreH32 : (1 <= n)) (PreH33 : (n <= 2000)) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  input_values n) ” &&
  “ (LcmPrefixState copied n mx_2 all) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro input_values n original copied finished_i retval a mx_2 a_2 mx i all H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  subst input_values
  have he:i=n:=by omega
  rw[he] at H17
  have hc:=copy_complete original copied n mx H4 H6 H16 (fun j hj=>(H8 j hj).1)
  have hs:=H17
  rw[hc.1,H4] at hs
  have ho:=prefix_outside original mx all H10 hc.2.2.1 hc.2.2.2 hs H1
  rw[←H4] at ho
  intro state hh
  exact ⟨ho,H17,hh.2⟩

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_7
  right
  intro input_values n original copied finished_i sorted retval a mx_2 base mx i all H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  have he:i=n:=by omega
  rw[he,H3] at H19
  have hb:=pointwise_permutation copied sorted H1 1 1000000000 (fun j hj=>H11 j (by omega))
  intro state hh
  exact ⟨H19,fun j hj=>hb j (by omega),hh.2⟩

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_8
  right
  intro input_values n original copied finished_i sorted retval a mx_3 base mx_2 i mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49
  intro state hh
  exact ⟨best_initial input_values mx_2,hh.2⟩

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_10
  right
  intro input_values n original copied finished_i sorted retval a mx_5 base mx_4 i mx a_3 mx_3 all_2 q_2 ans_2 a_2 mx_2 all q z ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95
  rw[quot_eq_div mx_2 q (by omega)]
  have hb:=two_divisors_bounds mx_2 q z (Znth z [q,mx_2/q] 0) H8 H11 H13 ⟨H15,H1⟩ rfl
  intro state hh
  exact ⟨scan_initial sorted _ hb.1,by change 1≤_;omega,hb.2,hb.1,hh.2⟩

theorem proof_of_solver_entail_wit_11_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_1
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_5 mx_4 all_3 q_3 ans_3 a_4 mx_3 all_2 q_2 z_2 ans_2 a_3 mx_2 all q z cap ans i present count a_2 retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133 H134 H135 H136
  rw[rem_eq_mod cap _ (by omega)] at H4
  have hv:=(H36 i (by omega)).1
  intro state hh
  exact ⟨scan_dividing sorted cap i present count a_2 retval_2 1 H27 H23 hv (Int.dvd_of_emod_eq_zero H4) H3 H41 (Or.inl ⟨H5,rfl⟩),hh.2⟩

theorem proof_of_solver_entail_wit_11_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_2
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_5 mx_4 all_3 q_3 ans_3 a_4 mx_3 all_2 q_2 z_2 ans_2 a_3 mx_2 all q z cap ans i present count a_2 retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133 H134 H135 H136
  rw[rem_eq_mod cap _ (by omega)] at H4
  have hv:=(H36 i (by omega)).1
  intro state hh
  exact ⟨scan_dividing sorted cap i present count a_2 retval_2 present H27 H23 hv (Int.dvd_of_emod_eq_zero H4) H3 H41 (Or.inr ⟨H5,rfl⟩),hh.2⟩

theorem proof_of_solver_entail_wit_11_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_3
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133
  rw[H2,rem_eq_mod d d (by omega),Int.emod_self] at H1
  contradiction

theorem proof_of_solver_entail_wit_11_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_4
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133
  rw[rem_eq_mod d _ (by omega)] at H1
  have hn:¬Znth i sorted 0∣d:=fun h=>H1 (Int.emod_eq_zero_of_dvd h)
  intro state hh
  exact ⟨scan_nondividing sorted d i present count l H24 H2 hn H38,hh.2⟩

theorem proof_of_solver_entail_wit_12_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_1
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133 H134
  subst input_values
  have he:copied=original:=H35.1.trans (sublist_self original n H6)
  rw[he] at H37
  have hi:i=Zlength sorted:=by omega
  rw[hi] at H39
  have hc:=scan_candidate sorted d present count l H21 H39 (by omega) H2
  have horig:=candidate_permutation sorted original d count H37.symm hc
  rw[quot_eq_div mx_2 q (by omega)] at H20
  rw[rem_eq_mod mx_2 q (by omega)] at H17
  intro state hh
  exact ⟨best_take original mx_2 q z d ans count ⟨H18,H19⟩ H17 H16 H20 H38 horig H1,hh.2⟩

theorem proof_of_solver_entail_wit_12_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_2
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133
  subst input_values
  have he:copied=original:=H34.1.trans (sublist_self original n H5)
  rw[he] at H36
  have hi:i=Zlength sorted:=by omega
  rw[hi] at H38
  rw[quot_eq_div mx_2 q (by omega)] at H19
  rw[rem_eq_mod mx_2 q (by omega)] at H16
  intro state hh
  refine ⟨best_skip original mx_2 q z d ans ⟨H17,H18⟩ H16 H15 H19 H37 ?_,hh.2⟩
  intro score hscore
  have hs:=candidate_permutation original sorted d score H36 hscore
  exact False.elim (scan_ineligible_lcm sorted d present count l H20 H38 H1 score hs)

theorem proof_of_solver_entail_wit_12_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_3
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132
  subst input_values
  have he:copied=original:=H33.1.trans (sublist_self original n H4)
  rw[he] at H35
  have hi:i=Zlength sorted:=by omega
  rw[hi] at H37
  rw[quot_eq_div mx_2 q (by omega)] at H18
  rw[rem_eq_mod mx_2 q (by omega)] at H15
  intro state hh
  refine ⟨best_skip original mx_2 q z d ans ⟨H16,H17⟩ H15 H14 H18 H36 ?_,hh.2⟩
  intro score hscore
  have hs:=candidate_permutation original sorted d score H35 hscore
  exact False.elim (scan_ineligible_present sorted d present count l H37 (by omega) score hs)

theorem proof_of_solver_entail_wit_12_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_4
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133 H134
  subst input_values
  have he:copied=original:=H35.1.trans (sublist_self original n H6)
  rw[he] at H37
  have hi:i=Zlength sorted:=by omega
  rw[hi] at H39
  have hc:=scan_candidate sorted d present count l H21 H39 (by omega) H2
  have horig:=candidate_permutation sorted original d count H37.symm hc
  rw[quot_eq_div mx_2 q (by omega)] at H20
  rw[rem_eq_mod mx_2 q (by omega)] at H17
  intro state hh
  refine ⟨best_skip original mx_2 q z d ans ⟨H18,H19⟩ H17 H16 H20 H38 ?_,hh.2⟩
  intro score hscore
  have heq:=hscore.2.1.trans horig.2.1.symm
  omega

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_13
  right
  intro input_values n original copied finished_i sorted retval a mx_4 base mx_3 i mx a_2 mx_2 all q ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70
  subst input_values
  have he:copied=original:=H18.1.trans (sublist_self original n H3)
  rw[he,H3,H10] at H19
  have hl:=prefix_full_exact original mx_2 H19
  intro state hh
  exact ⟨best_complete original mx_2 q ans H8 H11 H1 H15 hl H21,hh.2⟩

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_14_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_14_1
  right
  intro input_values n original copied finished_i sorted retval a mx_5 base mx_4 i mx a_3 mx_3 all_2 q_2 ans_2 a_2 mx_2 all q z ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95
  subst input_values
  rw[rem_eq_mod mx_2 q (by omega)] at H14
  intro state hh
  exact ⟨best_advance original mx_2 q z ans H11 (Or.inl ⟨H14,H13,H1⟩) H24,by simpa only[Int.add_sub_cancel] using H13,hh.2⟩

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_14_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_14_2
  right
  intro input_values n original copied finished_i sorted retval a mx_4 base mx_3 i mx a_2 mx_2 all q ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  subst input_values
  rw[rem_eq_mod mx_2 q (by omega)] at H1
  intro state hh
  exact ⟨best_advance original mx_2 q 0 ans H12 (Or.inr ⟨H1,rfl⟩) H22,by simpa only[Int.add_sub_cancel] using H2,hh.2⟩

private noncomputable def canonical_solver_partial_solve_wit_6_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (finished_i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= finished_i)) (PreH8 : (finished_i <= n)) (PreH9 : ((0 : Int) <= mx)) (PreH10 : (mx <= 1000000000)) (PreH11 : (CopyMaxState original copied finished_i mx)) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (original = input_values)) (PreH14 : (n = ((@Zlength Int) (original)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 2000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (intArray.full input n original)
  ** (intArray.seg a (0 : Int) finished_i copied)
  ** (intArray.undef_seg a finished_i n)
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ (((@Zlength Int) (copied)) = finished_i) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) ,
forall (PreH1 : (1 <= 9223372036854775807)) (PreH2 : (1 >= (-9223372036854775808))) (PreH3 : (mx <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (mx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (finished_i >= n)) (PreH8 : (a ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (original)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 2000)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= finished_i)) (PreH14 : (finished_i <= n)) (PreH15 : ((0 : Int) <= mx)) (PreH16 : (mx <= 1000000000)) (PreH17 : (CopyMaxState original copied finished_i mx)) (PreH18 : (retval ≠ (0 : Int))) (PreH19 : (original = input_values)) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "mx" ) )) # Int |-> (mx))
  ** (intArray.full input n original)
  ** (intArray.seg a (0 : Int) finished_i copied)
  ** ((( &( "all" ) )) # Int64 |-> (1))
|--
  “ (((@Zlength Int) (copied)) = finished_i) ”
)


theorem proof_of_solver_partial_solve_wit_6_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_partial_solve_wit_6_pure := by
  change canonical_solver_partial_solve_wit_6_pure
  unfold canonical_solver_partial_solve_wit_6_pure
  right
  intro input_values input n original copied finished_i retval a mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hl:=copy_length original copied finished_i mx (by omega) H17
  intro state hh
  exact hl

private noncomputable def canonical_solver_partial_solve_wit_8_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a_2 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH9 : (1 <= mx_2)) (PreH10 : (mx_2 <= 1000000000)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= all)) (PreH14 : (all <= (mx_2 + 1))) (PreH15 : (CopyMaxState original copied n mx_2)) (PreH16 : (LcmPrefixState copied i mx_2 all)) (PreH17 : (finished_i >= n)) (PreH18 : (a ≠ (0 : Int))) (PreH19 : (n = ((@Zlength Int) (original)))) (PreH20 : (1 <= n)) (PreH21 : (n <= 2000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= finished_i)) (PreH24 : (finished_i <= n)) (PreH25 : ((0 : Int) <= mx)) (PreH26 : (mx <= 1000000000)) (PreH27 : (CopyMaxState original copied finished_i mx)) (PreH28 : (retval ≠ (0 : Int))) (PreH29 : (original = input_values)) (PreH30 : (n = ((@Zlength Int) (original)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (mx_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all" ) )) # Int64 |-> (all))
  ** (intArray.full input n original)
|--
  “ ((Znth i copied (0 : Int)) <= mx_2) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (all <= 9223372036854775807)) (PreH2 : (all >= (-9223372036854775808))) (PreH3 : (i <= INT_MAX)) (PreH4 : (mx_2 <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (mx_2 >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a_2 ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (original)))) (PreH12 : (((@Zlength Int) (copied)) = n)) (PreH13 : (1 <= n)) (PreH14 : (n <= 2000)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH17 : (1 <= mx_2)) (PreH18 : (mx_2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (1 <= all)) (PreH22 : (all <= (mx_2 + 1))) (PreH23 : (CopyMaxState original copied n mx_2)) (PreH24 : (LcmPrefixState copied i mx_2 all)) (PreH25 : (finished_i >= n)) (PreH26 : (a ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (original)))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : ((0 : Int) <= finished_i)) (PreH32 : (finished_i <= n)) (PreH33 : ((0 : Int) <= mx)) (PreH34 : (mx <= 1000000000)) (PreH35 : (CopyMaxState original copied finished_i mx)) (PreH36 : (retval ≠ (0 : Int))) (PreH37 : (original = input_values)) (PreH38 : (n = ((@Zlength Int) (original)))) (PreH39 : (1 <= n)) (PreH40 : (n <= 2000)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n copied)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_2))
  ** ((( &( "mx" ) )) # Int |-> (mx_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all" ) )) # Int64 |-> (all))
  ** (intArray.full input n original)
|--
  “ ((Znth i copied (0 : Int)) <= mx_2) ”
)


theorem proof_of_solver_partial_solve_wit_8_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_partial_solve_wit_8_pure := by
  change canonical_solver_partial_solve_wit_8_pure
  unfold canonical_solver_partial_solve_wit_8_pure
  right
  intro input_values input n original copied finished_i retval a mx_2 a_2 mx i all H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hc:=copy_complete original copied n mx H11 H13 H23 (fun j hj=>(H15 j hj).1)
  intro state hh
  apply hc.2.2.2
  rw[←hc.1]
  exact Geo.nth_mem copied i (by omega)

theorem proof_of_solver_partial_solve_wit_18_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_partial_solve_wit_18_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_partial_solve_wit_18_pure
  right
  intro input_values input n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133 H134 H135 H136 H137 H138 H139 H140 H141 H142 H143 H144 H145 H146 H147 H148 H149 H150 H151 H152 H153 H154 H155
  rw[rem_eq_mod d _ (by omega)] at H23
  have hd:Znth i sorted 0∣d:=Int.dvd_of_emod_eq_zero H23
  intro state hh
  exact Int.le_of_dvd (by omega) hd

theorem proof_of_solver_safety_wit_38 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_38 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_38
  intros
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_solver_safety_wit_40 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_40 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_40
  intros
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_solver_safety_wit_42 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_42 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_42
  intros
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_solver_safety_wit_44 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_44 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_44
  intros
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_solver_safety_wit_46 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_46 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_46
  intros
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_solver_safety_wit_48 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_48 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_48
  intros
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_solver_safety_wit_50 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_50 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_safety_wit_50
  intros
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_proof_manual
