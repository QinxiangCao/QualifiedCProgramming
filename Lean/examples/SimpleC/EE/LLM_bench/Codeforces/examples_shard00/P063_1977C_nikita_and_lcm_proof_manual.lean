import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_proof_manual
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

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (input_values)))) (PreH2 : (((@Zlength Int) (input_values)) <= 2000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> ((1 <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) ,
  (intArray.full input n input_values)
|--
  EX original : (List Int),
  “ (original = input_values) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n original)
) ∨
(
forall (input_values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (input_values)))) (PreH2 : (((@Zlength Int) (input_values)) <= 2000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> ((1 <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_1  := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_1
  intro input_values input n H1 H2 H3 H4
  Exists input_values
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first
      | rfl
      | assumption
      | (change 1 ≤ n; omega)
      | (change n ≤ 2000; omega)
      | exact (fun k hk => H3 k (by omega))

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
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

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (Permutation copied sorted)) (PreH2 : (((@Zlength Int) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_2 n sorted)
  ** (intArray.full input n original)
|--
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ (all = all) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = all) ” &&
  “ (i >= n) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= all) ” &&
  “ (all <= (all + 1)) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied i all all) ” &&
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
  ** (intArray.full a_2 n sorted)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (Permutation copied sorted)) (PreH2 : (((@Zlength Int) (sorted)) = n)) (PreH3 : (all = mx_2)) (PreH4 : (i >= n)) (PreH5 : (a_2 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH12 : (1 <= mx_2)) (PreH13 : (mx_2 <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (1 <= all)) (PreH17 : (all <= (mx_2 + 1))) (PreH18 : (CopyMaxState original copied n mx_2)) (PreH19 : (LcmPrefixState copied i mx_2 all)) (PreH20 : (finished_i >= n)) (PreH21 : (a ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (original)))) (PreH23 : (1 <= n)) (PreH24 : (n <= 2000)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= finished_i)) (PreH27 : (finished_i <= n)) (PreH28 : ((0 : Int) <= mx)) (PreH29 : (mx <= 1000000000)) (PreH30 : (CopyMaxState original copied finished_i mx)) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (original = input_values)) (PreH33 : (n = ((@Zlength Int) (original)))) (PreH34 : (1 <= n)) (PreH35 : (n <= 2000)) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (LcmPrefixState copied n mx_2 mx_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro input_values n original copied finished_i sorted retval a mx_2 base mx i all H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  have he:i=n:=by omega
  rw[he,H3] at H19
  have hb:=pointwise_permutation copied sorted H1 1 1000000000 (fun j hj=>H11 j (by omega))
  intro state hh
  exact ⟨H19,fun j hj=>hb j (by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : (all = all)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH12 : (CopyMaxState original copied n all)) (PreH13 : (LcmPrefixState copied n all all)) (PreH14 : (Permutation copied sorted)) (PreH15 : (Permutation copied sorted)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (all = mx_2)) (PreH18 : (i >= n)) (PreH19 : (a_2 ≠ (0 : Int))) (PreH20 : (n = ((@Zlength Int) (original)))) (PreH21 : (((@Zlength Int) (copied)) = n)) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH26 : (1 <= mx_2)) (PreH27 : (mx_2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= all)) (PreH31 : (all <= (mx_2 + 1))) (PreH32 : (CopyMaxState original copied n mx_2)) (PreH33 : (LcmPrefixState copied i mx_2 all)) (PreH34 : (finished_i >= n)) (PreH35 : (a ≠ (0 : Int))) (PreH36 : (n = ((@Zlength Int) (original)))) (PreH37 : (1 <= n)) (PreH38 : (n <= 2000)) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH40 : ((0 : Int) <= finished_i)) (PreH41 : (finished_i <= n)) (PreH42 : ((0 : Int) <= mx)) (PreH43 : (mx <= 1000000000)) (PreH44 : (CopyMaxState original copied finished_i mx)) (PreH45 : (retval ≠ (0 : Int))) (PreH46 : (original = input_values)) (PreH47 : (n = ((@Zlength Int) (original)))) (PreH48 : (1 <= n)) (PreH49 : (n <= 2000)) (PreH50 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_2 n sorted)
|--
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ (all = all) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 31624) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((1 - 1) * (1 - 1)) <= all) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original all 1 (0 : Int) (0 : Int)) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_2 n sorted)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) ,
forall (PreH1 : (a_2 ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (original)))) (PreH3 : (((@Zlength Int) (copied)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000)) (PreH7 : (1 <= all)) (PreH8 : (all <= 1000000000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH11 : (CopyMaxState original copied n all)) (PreH12 : (LcmPrefixState copied n all all)) (PreH13 : (Permutation copied sorted)) (PreH14 : (Permutation copied sorted)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (all = mx_2)) (PreH17 : (i >= n)) (PreH18 : (a_2 ≠ (0 : Int))) (PreH19 : (n = ((@Zlength Int) (original)))) (PreH20 : (((@Zlength Int) (copied)) = n)) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH25 : (1 <= mx_2)) (PreH26 : (mx_2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (1 <= all)) (PreH30 : (all <= (mx_2 + 1))) (PreH31 : (CopyMaxState original copied n mx_2)) (PreH32 : (LcmPrefixState copied i mx_2 all)) (PreH33 : (finished_i >= n)) (PreH34 : (a ≠ (0 : Int))) (PreH35 : (n = ((@Zlength Int) (original)))) (PreH36 : (1 <= n)) (PreH37 : (n <= 2000)) (PreH38 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH39 : ((0 : Int) <= finished_i)) (PreH40 : (finished_i <= n)) (PreH41 : ((0 : Int) <= mx)) (PreH42 : (mx <= 1000000000)) (PreH43 : (CopyMaxState original copied finished_i mx)) (PreH44 : (retval ≠ (0 : Int))) (PreH45 : (original = input_values)) (PreH46 : (n = ((@Zlength Int) (original)))) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorBestState input_values mx_2 1 (0 : Int) (0 : Int)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro input_values n original copied finished_i sorted retval a mx_3 base mx_2 i mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49
  intro state hh
  exact ⟨best_initial input_values mx_2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))))
  ** (intArray.full input n original)
  ** (intArray.full a_4 n sorted)
|--
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < 2) ” &&
  “ ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) = (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))) ” &&
  “ ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) <= mx_4) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ (DivisorScanState sorted (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) (0 : Int) (0 : Int) (0 : Int) 1) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_4 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z < 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorScanState sorted (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) (0 : Int) (0 : Int) (0 : Int) 1) ” &&
  “ (1 <= ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) + 1)) ” &&
  “ ((Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int)) <= mx_4) ” &&
  “ (1 <= (Znth z (q_2 :: ((Z.quot mx_4 q_2) :: (@List.nil Int))) (0 : Int))) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro input_values n original copied finished_i sorted retval a mx_5 base mx_4 i mx a_3 mx_3 all_2 q_2 ans_2 a_2 mx_2 all q z ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95
  rw[quot_eq_div mx_2 q (by omega)]
  have hb:=two_divisors_bounds mx_2 q z (Znth z [q,mx_2/q] 0) H8 H11 H13 ⟨H15,H1⟩ rfl
  intro state hh
  exact ⟨scan_initial sorted _ hb.1,by change 1≤_;omega,hb.2,hb.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_11_1 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= n) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= (count + 1)) ” &&
  “ ((count + 1) <= (i_2 + 1)) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval_2 <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d (i_2 + 1) 1 (count + 1) retval_2) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorScanState sorted d (i_2 + 1) 1 (count + 1) retval_2) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_11_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_1 := by
  change canonical_solver_entail_wit_11_1
  unfold canonical_solver_entail_wit_11_1
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_5 mx_4 all_3 q_3 ans_3 a_4 mx_3 all_2 q_2 z_2 ans_2 a_3 mx_2 all q z cap ans i present count a_2 retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133 H134 H135 H136
  rw[rem_eq_mod cap _ (by omega)] at H4
  have hv:=(H36 i (by omega)).1
  intro state hh
  exact ⟨scan_dividing sorted cap i present count a_2 retval_2 1 H27 H23 hv (Int.dvd_of_emod_eq_zero H4) H3 H41 (Or.inl ⟨H5,rfl⟩),hh.2⟩

private noncomputable def canonical_solver_entail_wit_11_2 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= (count + 1)) ” &&
  “ ((count + 1) <= (i_2 + 1)) ” &&
  “ (1 <= retval_2) ” &&
  “ (retval_2 <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d (i_2 + 1) present (count + 1) retval_2) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= (d + 1))) (PreH3 : (LcmCapValue l (Znth i_2 sorted (0 : Int)) d retval_2)) (PreH4 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH5 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH6 : (i_2 < n)) (PreH7 : (a_5 ≠ (0 : Int))) (PreH8 : (n = ((@Zlength Int) (original)))) (PreH9 : (((@Zlength Int) (copied)) = n)) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2000)) (PreH13 : (1 <= mx_5)) (PreH14 : (mx_5 <= 1000000000)) (PreH15 : (all_4 = mx_5)) (PreH16 : (1 <= q_3)) (PreH17 : (q_3 <= 31623)) (PreH18 : ((q_3 * q_3) <= mx_5)) (PreH19 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH20 : ((0 : Int) <= z_2)) (PreH21 : (z_2 < 2)) (PreH22 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH23 : (1 <= d)) (PreH24 : (d <= mx_5)) (PreH25 : ((0 : Int) <= ans_3)) (PreH26 : (ans_3 <= n)) (PreH27 : ((0 : Int) <= i_2)) (PreH28 : (i_2 <= n)) (PreH29 : ((0 : Int) <= present)) (PreH30 : (present <= 1)) (PreH31 : ((0 : Int) <= count)) (PreH32 : (count <= i_2)) (PreH33 : (1 <= l)) (PreH34 : (l <= (d + 1))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH37 : (CopyMaxState original copied n mx_5)) (PreH38 : (LcmPrefixState copied n mx_5 all_4)) (PreH39 : (Permutation copied sorted)) (PreH40 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH41 : (DivisorScanState sorted d i_2 present count l)) (PreH42 : (z < 2)) (PreH43 : (a_4 ≠ (0 : Int))) (PreH44 : (n = ((@Zlength Int) (original)))) (PreH45 : (((@Zlength Int) (copied)) = n)) (PreH46 : (((@Zlength Int) (sorted)) = n)) (PreH47 : (1 <= n)) (PreH48 : (n <= 2000)) (PreH49 : (1 <= mx_4)) (PreH50 : (mx_4 <= 1000000000)) (PreH51 : (all_3 = mx_4)) (PreH52 : (1 <= q_2)) (PreH53 : (q_2 <= 31623)) (PreH54 : ((q_2 * q_2) <= mx_4)) (PreH55 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH56 : ((0 : Int) <= z)) (PreH57 : (z <= 2)) (PreH58 : ((0 : Int) <= ans_2)) (PreH59 : (ans_2 <= n)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH62 : (CopyMaxState original copied n mx_4)) (PreH63 : (LcmPrefixState copied n mx_4 all_3)) (PreH64 : (Permutation copied sorted)) (PreH65 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH66 : ((Z.rem mx_3 q) = (0 : Int))) (PreH67 : ((q * q) <= mx_3)) (PreH68 : (a_3 ≠ (0 : Int))) (PreH69 : (n = ((@Zlength Int) (original)))) (PreH70 : (((@Zlength Int) (copied)) = n)) (PreH71 : (((@Zlength Int) (sorted)) = n)) (PreH72 : (1 <= n)) (PreH73 : (n <= 2000)) (PreH74 : (1 <= mx_3)) (PreH75 : (mx_3 <= 1000000000)) (PreH76 : (all_2 = mx_3)) (PreH77 : (1 <= q)) (PreH78 : (q <= 31624)) (PreH79 : ((0 : Int) <= ans)) (PreH80 : (ans <= n)) (PreH81 : (((q - 1) * (q - 1)) <= mx_3)) (PreH82 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH83 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH84 : (CopyMaxState original copied n mx_3)) (PreH85 : (LcmPrefixState copied n mx_3 all_2)) (PreH86 : (Permutation copied sorted)) (PreH87 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH88 : (a_2 ≠ (0 : Int))) (PreH89 : (n = ((@Zlength Int) (original)))) (PreH90 : (((@Zlength Int) (copied)) = n)) (PreH91 : (((@Zlength Int) (sorted)) = n)) (PreH92 : (1 <= n)) (PreH93 : (n <= 2000)) (PreH94 : (1 <= all)) (PreH95 : (all <= 1000000000)) (PreH96 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH97 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH98 : (CopyMaxState original copied n all)) (PreH99 : (LcmPrefixState copied n all all)) (PreH100 : (Permutation copied sorted)) (PreH101 : (Permutation copied sorted)) (PreH102 : (((@Zlength Int) (sorted)) = n)) (PreH103 : (all = mx_2)) (PreH104 : (i >= n)) (PreH105 : (a_2 ≠ (0 : Int))) (PreH106 : (n = ((@Zlength Int) (original)))) (PreH107 : (((@Zlength Int) (copied)) = n)) (PreH108 : (1 <= n)) (PreH109 : (n <= 2000)) (PreH110 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH111 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH112 : (1 <= mx_2)) (PreH113 : (mx_2 <= 1000000000)) (PreH114 : ((0 : Int) <= i)) (PreH115 : (i <= n)) (PreH116 : (1 <= all)) (PreH117 : (all <= (mx_2 + 1))) (PreH118 : (CopyMaxState original copied n mx_2)) (PreH119 : (LcmPrefixState copied i mx_2 all)) (PreH120 : (finished_i >= n)) (PreH121 : (a ≠ (0 : Int))) (PreH122 : (n = ((@Zlength Int) (original)))) (PreH123 : (1 <= n)) (PreH124 : (n <= 2000)) (PreH125 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH126 : ((0 : Int) <= finished_i)) (PreH127 : (finished_i <= n)) (PreH128 : ((0 : Int) <= mx)) (PreH129 : (mx <= 1000000000)) (PreH130 : (CopyMaxState original copied finished_i mx)) (PreH131 : (retval ≠ (0 : Int))) (PreH132 : (original = input_values)) (PreH133 : (n = ((@Zlength Int) (original)))) (PreH134 : (1 <= n)) (PreH135 : (n <= 2000)) (PreH136 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorScanState sorted d (i_2 + 1) present (count + 1) retval_2) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_11_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_2 := by
  change canonical_solver_entail_wit_11_2
  unfold canonical_solver_entail_wit_11_2
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_5 mx_4 all_3 q_3 ans_3 a_4 mx_3 all_2 q_2 z_2 ans_2 a_3 mx_2 all q z cap ans i present count a_2 retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133 H134 H135 H136
  rw[rem_eq_mod cap _ (by omega)] at H4
  have hv:=(H36 i (by omega)).1
  intro state hh
  exact ⟨scan_dividing sorted cap i present count a_2 retval_2 present H27 H23 hv (Int.dvd_of_emod_eq_zero H4) H3 H41 (Or.inr ⟨H5,rfl⟩),hh.2⟩

private noncomputable def canonical_solver_entail_wit_11_3 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= n) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (i_2 + 1)) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d (i_2 + 1) 1 count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) = d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorScanState sorted d (i_2 + 1) 1 count l) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_11_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_3 := by
  change canonical_solver_entail_wit_11_3
  unfold canonical_solver_entail_wit_11_3
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133
  rw[H2,rem_eq_mod d d (by omega),Int.emod_self] at H1
  contradiction

private noncomputable def canonical_solver_entail_wit_11_4 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_5 n sorted)
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= z_2) ” &&
  “ (z_2 < 2) ” &&
  “ (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int))) ” &&
  “ (1 <= d) ” &&
  “ (d <= mx_5) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= n) ” &&
  “ ((0 : Int) <= present) ” &&
  “ (present <= 1) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= (i_2 + 1)) ” &&
  “ (1 <= l) ” &&
  “ (l <= (d + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 z_2 ans_3) ” &&
  “ (DivisorScanState sorted d (i_2 + 1) present count l) ” &&
  “ (z < 2) ” &&
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= q_2) ” &&
  “ (q_2 <= 31623) ” &&
  “ ((q_2 * q_2) <= mx_4) ” &&
  “ ((Z.rem mx_4 q_2) = (0 : Int)) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z <= 2) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 q_2 z ans_2) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorScanState sorted d (i_2 + 1) present count l) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_11_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_11_4 := by
  change canonical_solver_entail_wit_11_4
  unfold canonical_solver_entail_wit_11_4
  right
  intro input_values n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133
  rw[rem_eq_mod d _ (by omega)] at H1
  have hn:¬Znth i sorted 0∣d:=fun h=>H1 (Int.emod_eq_zero_of_dvd h)
  intro state hh
  exact ⟨scan_nondividing sorted d i present count l H24 H2 hn H38,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12_1 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= (z_2 + 1)) ” &&
  “ ((z_2 + 1) <= 2) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 (z_2 + 1) count) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count > ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1) count) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_12_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_1 := by
  change canonical_solver_entail_wit_12_1
  unfold canonical_solver_entail_wit_12_1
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

private noncomputable def canonical_solver_entail_wit_12_2 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l ≠ d)) (PreH2 : (present = (0 : Int))) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= (z_2 + 1)) ” &&
  “ ((z_2 + 1) <= 2) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 (z_2 + 1) ans_3) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l ≠ d)) (PreH2 : (present = (0 : Int))) (PreH3 : (i_2 >= n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_12_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_2 := by
  change canonical_solver_entail_wit_12_2
  unfold canonical_solver_entail_wit_12_2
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

private noncomputable def canonical_solver_entail_wit_12_3 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (present ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= (z_2 + 1)) ” &&
  “ ((z_2 + 1) <= 2) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 (z_2 + 1) ans_3) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (present ≠ (0 : Int))) (PreH2 : (i_2 >= n)) (PreH3 : (a_5 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_5)) (PreH10 : (mx_5 <= 1000000000)) (PreH11 : (all_4 = mx_5)) (PreH12 : (1 <= q_3)) (PreH13 : (q_3 <= 31623)) (PreH14 : ((q_3 * q_3) <= mx_5)) (PreH15 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH16 : ((0 : Int) <= z_2)) (PreH17 : (z_2 < 2)) (PreH18 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH19 : (1 <= d)) (PreH20 : (d <= mx_5)) (PreH21 : ((0 : Int) <= ans_3)) (PreH22 : (ans_3 <= n)) (PreH23 : ((0 : Int) <= i_2)) (PreH24 : (i_2 <= n)) (PreH25 : ((0 : Int) <= present)) (PreH26 : (present <= 1)) (PreH27 : ((0 : Int) <= count)) (PreH28 : (count <= i_2)) (PreH29 : (1 <= l)) (PreH30 : (l <= (d + 1))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n mx_5)) (PreH34 : (LcmPrefixState copied n mx_5 all_4)) (PreH35 : (Permutation copied sorted)) (PreH36 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH37 : (DivisorScanState sorted d i_2 present count l)) (PreH38 : (z < 2)) (PreH39 : (a_4 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (((@Zlength Int) (sorted)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : (1 <= mx_4)) (PreH46 : (mx_4 <= 1000000000)) (PreH47 : (all_3 = mx_4)) (PreH48 : (1 <= q_2)) (PreH49 : (q_2 <= 31623)) (PreH50 : ((q_2 * q_2) <= mx_4)) (PreH51 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH52 : ((0 : Int) <= z)) (PreH53 : (z <= 2)) (PreH54 : ((0 : Int) <= ans_2)) (PreH55 : (ans_2 <= n)) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH58 : (CopyMaxState original copied n mx_4)) (PreH59 : (LcmPrefixState copied n mx_4 all_3)) (PreH60 : (Permutation copied sorted)) (PreH61 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH62 : ((Z.rem mx_3 q) = (0 : Int))) (PreH63 : ((q * q) <= mx_3)) (PreH64 : (a_3 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (((@Zlength Int) (sorted)) = n)) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : (1 <= mx_3)) (PreH71 : (mx_3 <= 1000000000)) (PreH72 : (all_2 = mx_3)) (PreH73 : (1 <= q)) (PreH74 : (q <= 31624)) (PreH75 : ((0 : Int) <= ans)) (PreH76 : (ans <= n)) (PreH77 : (((q - 1) * (q - 1)) <= mx_3)) (PreH78 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH80 : (CopyMaxState original copied n mx_3)) (PreH81 : (LcmPrefixState copied n mx_3 all_2)) (PreH82 : (Permutation copied sorted)) (PreH83 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH84 : (a_2 ≠ (0 : Int))) (PreH85 : (n = ((@Zlength Int) (original)))) (PreH86 : (((@Zlength Int) (copied)) = n)) (PreH87 : (((@Zlength Int) (sorted)) = n)) (PreH88 : (1 <= n)) (PreH89 : (n <= 2000)) (PreH90 : (1 <= all)) (PreH91 : (all <= 1000000000)) (PreH92 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH94 : (CopyMaxState original copied n all)) (PreH95 : (LcmPrefixState copied n all all)) (PreH96 : (Permutation copied sorted)) (PreH97 : (Permutation copied sorted)) (PreH98 : (((@Zlength Int) (sorted)) = n)) (PreH99 : (all = mx_2)) (PreH100 : (i >= n)) (PreH101 : (a_2 ≠ (0 : Int))) (PreH102 : (n = ((@Zlength Int) (original)))) (PreH103 : (((@Zlength Int) (copied)) = n)) (PreH104 : (1 <= n)) (PreH105 : (n <= 2000)) (PreH106 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH108 : (1 <= mx_2)) (PreH109 : (mx_2 <= 1000000000)) (PreH110 : ((0 : Int) <= i)) (PreH111 : (i <= n)) (PreH112 : (1 <= all)) (PreH113 : (all <= (mx_2 + 1))) (PreH114 : (CopyMaxState original copied n mx_2)) (PreH115 : (LcmPrefixState copied i mx_2 all)) (PreH116 : (finished_i >= n)) (PreH117 : (a ≠ (0 : Int))) (PreH118 : (n = ((@Zlength Int) (original)))) (PreH119 : (1 <= n)) (PreH120 : (n <= 2000)) (PreH121 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH122 : ((0 : Int) <= finished_i)) (PreH123 : (finished_i <= n)) (PreH124 : ((0 : Int) <= mx)) (PreH125 : (mx <= 1000000000)) (PreH126 : (CopyMaxState original copied finished_i mx)) (PreH127 : (retval ≠ (0 : Int))) (PreH128 : (original = input_values)) (PreH129 : (n = ((@Zlength Int) (original)))) (PreH130 : (1 <= n)) (PreH131 : (n <= 2000)) (PreH132 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_12_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_3 := by
  change canonical_solver_entail_wit_12_3
  unfold canonical_solver_entail_wit_12_3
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

private noncomputable def canonical_solver_entail_wit_12_4 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ (a_5 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_5) ” &&
  “ (mx_5 <= 1000000000) ” &&
  “ (all_4 = mx_5) ” &&
  “ (1 <= q_3) ” &&
  “ (q_3 <= 31623) ” &&
  “ ((q_3 * q_3) <= mx_5) ” &&
  “ ((Z.rem mx_5 q_3) = (0 : Int)) ” &&
  “ ((0 : Int) <= (z_2 + 1)) ” &&
  “ ((z_2 + 1) <= 2) ” &&
  “ ((0 : Int) <= ans_3) ” &&
  “ (ans_3 <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_5) ” &&
  “ (LcmPrefixState copied n mx_5 all_4) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_5 q_3 (z_2 + 1) ans_3) ” &&
  “ ((Z.rem mx_3 q) = (0 : Int)) ” &&
  “ ((q * q) <= mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_5 n sorted)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (count <= ans_3)) (PreH2 : (l = d)) (PreH3 : (present = (0 : Int))) (PreH4 : (i_2 >= n)) (PreH5 : (a_5 ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (original)))) (PreH7 : (((@Zlength Int) (copied)) = n)) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= mx_5)) (PreH12 : (mx_5 <= 1000000000)) (PreH13 : (all_4 = mx_5)) (PreH14 : (1 <= q_3)) (PreH15 : (q_3 <= 31623)) (PreH16 : ((q_3 * q_3) <= mx_5)) (PreH17 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH18 : ((0 : Int) <= z_2)) (PreH19 : (z_2 < 2)) (PreH20 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH21 : (1 <= d)) (PreH22 : (d <= mx_5)) (PreH23 : ((0 : Int) <= ans_3)) (PreH24 : (ans_3 <= n)) (PreH25 : ((0 : Int) <= i_2)) (PreH26 : (i_2 <= n)) (PreH27 : ((0 : Int) <= present)) (PreH28 : (present <= 1)) (PreH29 : ((0 : Int) <= count)) (PreH30 : (count <= i_2)) (PreH31 : (1 <= l)) (PreH32 : (l <= (d + 1))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH34 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH35 : (CopyMaxState original copied n mx_5)) (PreH36 : (LcmPrefixState copied n mx_5 all_4)) (PreH37 : (Permutation copied sorted)) (PreH38 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH39 : (DivisorScanState sorted d i_2 present count l)) (PreH40 : (z < 2)) (PreH41 : (a_4 ≠ (0 : Int))) (PreH42 : (n = ((@Zlength Int) (original)))) (PreH43 : (((@Zlength Int) (copied)) = n)) (PreH44 : (((@Zlength Int) (sorted)) = n)) (PreH45 : (1 <= n)) (PreH46 : (n <= 2000)) (PreH47 : (1 <= mx_4)) (PreH48 : (mx_4 <= 1000000000)) (PreH49 : (all_3 = mx_4)) (PreH50 : (1 <= q_2)) (PreH51 : (q_2 <= 31623)) (PreH52 : ((q_2 * q_2) <= mx_4)) (PreH53 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH54 : ((0 : Int) <= z)) (PreH55 : (z <= 2)) (PreH56 : ((0 : Int) <= ans_2)) (PreH57 : (ans_2 <= n)) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH60 : (CopyMaxState original copied n mx_4)) (PreH61 : (LcmPrefixState copied n mx_4 all_3)) (PreH62 : (Permutation copied sorted)) (PreH63 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH64 : ((Z.rem mx_3 q) = (0 : Int))) (PreH65 : ((q * q) <= mx_3)) (PreH66 : (a_3 ≠ (0 : Int))) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (((@Zlength Int) (copied)) = n)) (PreH69 : (((@Zlength Int) (sorted)) = n)) (PreH70 : (1 <= n)) (PreH71 : (n <= 2000)) (PreH72 : (1 <= mx_3)) (PreH73 : (mx_3 <= 1000000000)) (PreH74 : (all_2 = mx_3)) (PreH75 : (1 <= q)) (PreH76 : (q <= 31624)) (PreH77 : ((0 : Int) <= ans)) (PreH78 : (ans <= n)) (PreH79 : (((q - 1) * (q - 1)) <= mx_3)) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH81 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH82 : (CopyMaxState original copied n mx_3)) (PreH83 : (LcmPrefixState copied n mx_3 all_2)) (PreH84 : (Permutation copied sorted)) (PreH85 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH86 : (a_2 ≠ (0 : Int))) (PreH87 : (n = ((@Zlength Int) (original)))) (PreH88 : (((@Zlength Int) (copied)) = n)) (PreH89 : (((@Zlength Int) (sorted)) = n)) (PreH90 : (1 <= n)) (PreH91 : (n <= 2000)) (PreH92 : (1 <= all)) (PreH93 : (all <= 1000000000)) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH96 : (CopyMaxState original copied n all)) (PreH97 : (LcmPrefixState copied n all all)) (PreH98 : (Permutation copied sorted)) (PreH99 : (Permutation copied sorted)) (PreH100 : (((@Zlength Int) (sorted)) = n)) (PreH101 : (all = mx_2)) (PreH102 : (i >= n)) (PreH103 : (a_2 ≠ (0 : Int))) (PreH104 : (n = ((@Zlength Int) (original)))) (PreH105 : (((@Zlength Int) (copied)) = n)) (PreH106 : (1 <= n)) (PreH107 : (n <= 2000)) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH109 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH110 : (1 <= mx_2)) (PreH111 : (mx_2 <= 1000000000)) (PreH112 : ((0 : Int) <= i)) (PreH113 : (i <= n)) (PreH114 : (1 <= all)) (PreH115 : (all <= (mx_2 + 1))) (PreH116 : (CopyMaxState original copied n mx_2)) (PreH117 : (LcmPrefixState copied i mx_2 all)) (PreH118 : (finished_i >= n)) (PreH119 : (a ≠ (0 : Int))) (PreH120 : (n = ((@Zlength Int) (original)))) (PreH121 : (1 <= n)) (PreH122 : (n <= 2000)) (PreH123 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH124 : ((0 : Int) <= finished_i)) (PreH125 : (finished_i <= n)) (PreH126 : ((0 : Int) <= mx)) (PreH127 : (mx <= 1000000000)) (PreH128 : (CopyMaxState original copied finished_i mx)) (PreH129 : (retval ≠ (0 : Int))) (PreH130 : (original = input_values)) (PreH131 : (n = ((@Zlength Int) (original)))) (PreH132 : (1 <= n)) (PreH133 : (n <= 2000)) (PreH134 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorBestState input_values mx_5 q_3 (z_2 + 1) ans_3) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_12_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_12_4 := by
  change canonical_solver_entail_wit_12_4
  unfold canonical_solver_entail_wit_12_4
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

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) > mx_3)) (PreH2 : (a_3 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1) * (q - 1)) <= mx_3)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3)) (PreH19 : (LcmPrefixState copied n mx_3 all_2)) (PreH20 : (Permutation copied sorted)) (PreH21 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH22 : (a_2 ≠ (0 : Int))) (PreH23 : (n = ((@Zlength Int) (original)))) (PreH24 : (((@Zlength Int) (copied)) = n)) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all)) (PreH33 : (LcmPrefixState copied n all all)) (PreH34 : (Permutation copied sorted)) (PreH35 : (Permutation copied sorted)) (PreH36 : (((@Zlength Int) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : ((0 : Int) <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1))) (PreH52 : (CopyMaxState original copied n mx_2)) (PreH53 : (LcmPrefixState copied i mx_2 all)) (PreH54 : (finished_i >= n)) (PreH55 : (a ≠ (0 : Int))) (PreH56 : (n = ((@Zlength Int) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH60 : ((0 : Int) <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : ((0 : Int) <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx)) (PreH65 : (retval ≠ (0 : Int))) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_3 n sorted)
|--
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (mx_3 = mx_3) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  original ans) ” &&
  “ ((q * q) > mx_3) ” &&
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (mx_3 = mx_3) ” &&
  “ (1 <= q) ” &&
  “ (q <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ (((q - 1) * (q - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 mx_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 q (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_3 n sorted)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((q * q) > mx_3)) (PreH2 : (a_3 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_3)) (PreH9 : (mx_3 <= 1000000000)) (PreH10 : (all_2 = mx_3)) (PreH11 : (1 <= q)) (PreH12 : (q <= 31624)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= n)) (PreH15 : (((q - 1) * (q - 1)) <= mx_3)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH18 : (CopyMaxState original copied n mx_3)) (PreH19 : (LcmPrefixState copied n mx_3 all_2)) (PreH20 : (Permutation copied sorted)) (PreH21 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH22 : (a_2 ≠ (0 : Int))) (PreH23 : (n = ((@Zlength Int) (original)))) (PreH24 : (((@Zlength Int) (copied)) = n)) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= all)) (PreH29 : (all <= 1000000000)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH32 : (CopyMaxState original copied n all)) (PreH33 : (LcmPrefixState copied n all all)) (PreH34 : (Permutation copied sorted)) (PreH35 : (Permutation copied sorted)) (PreH36 : (((@Zlength Int) (sorted)) = n)) (PreH37 : (all = mx_2)) (PreH38 : (i >= n)) (PreH39 : (a_2 ≠ (0 : Int))) (PreH40 : (n = ((@Zlength Int) (original)))) (PreH41 : (((@Zlength Int) (copied)) = n)) (PreH42 : (1 <= n)) (PreH43 : (n <= 2000)) (PreH44 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH46 : (1 <= mx_2)) (PreH47 : (mx_2 <= 1000000000)) (PreH48 : ((0 : Int) <= i)) (PreH49 : (i <= n)) (PreH50 : (1 <= all)) (PreH51 : (all <= (mx_2 + 1))) (PreH52 : (CopyMaxState original copied n mx_2)) (PreH53 : (LcmPrefixState copied i mx_2 all)) (PreH54 : (finished_i >= n)) (PreH55 : (a ≠ (0 : Int))) (PreH56 : (n = ((@Zlength Int) (original)))) (PreH57 : (1 <= n)) (PreH58 : (n <= 2000)) (PreH59 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH60 : ((0 : Int) <= finished_i)) (PreH61 : (finished_i <= n)) (PreH62 : ((0 : Int) <= mx)) (PreH63 : (mx <= 1000000000)) (PreH64 : (CopyMaxState original copied finished_i mx)) (PreH65 : (retval ≠ (0 : Int))) (PreH66 : (original = input_values)) (PreH67 : (n = ((@Zlength Int) (original)))) (PreH68 : (1 <= n)) (PreH69 : (n <= 2000)) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.Spec  input_values ans) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  right
  intro input_values n original copied finished_i sorted retval a mx_4 base mx_3 i mx a_2 mx_2 all q ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70
  subst input_values
  have he:copied=original:=H18.1.trans (sublist_self original n H3)
  rw[he,H3,H10] at H19
  have hl:=prefix_full_exact original mx_2 H19
  intro state hh
  exact ⟨best_complete original mx_2 q ans H8 H11 H1 H15 hl H21,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_1 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z >= 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_4 n sorted)
|--
  “ (a_4 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_4) ” &&
  “ (mx_4 <= 1000000000) ” &&
  “ (all_3 = mx_4) ” &&
  “ (1 <= (q_2 + 1)) ” &&
  “ ((q_2 + 1) <= 31624) ” &&
  “ ((0 : Int) <= ans_2) ” &&
  “ (ans_2 <= n) ” &&
  “ ((((q_2 + 1) - 1) * ((q_2 + 1) - 1)) <= mx_4) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_4) ” &&
  “ (LcmPrefixState copied n mx_4 all_3) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_4 (q_2 + 1) (0 : Int) ans_2) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_4 n sorted)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) ,
forall (PreH1 : (z >= 2)) (PreH2 : (a_4 ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (original)))) (PreH4 : (((@Zlength Int) (copied)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= mx_4)) (PreH9 : (mx_4 <= 1000000000)) (PreH10 : (all_3 = mx_4)) (PreH11 : (1 <= q_2)) (PreH12 : (q_2 <= 31623)) (PreH13 : ((q_2 * q_2) <= mx_4)) (PreH14 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH15 : ((0 : Int) <= z)) (PreH16 : (z <= 2)) (PreH17 : ((0 : Int) <= ans_2)) (PreH18 : (ans_2 <= n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH21 : (CopyMaxState original copied n mx_4)) (PreH22 : (LcmPrefixState copied n mx_4 all_3)) (PreH23 : (Permutation copied sorted)) (PreH24 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH25 : ((Z.rem mx_3 q) = (0 : Int))) (PreH26 : ((q * q) <= mx_3)) (PreH27 : (a_3 ≠ (0 : Int))) (PreH28 : (n = ((@Zlength Int) (original)))) (PreH29 : (((@Zlength Int) (copied)) = n)) (PreH30 : (((@Zlength Int) (sorted)) = n)) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= mx_3)) (PreH34 : (mx_3 <= 1000000000)) (PreH35 : (all_2 = mx_3)) (PreH36 : (1 <= q)) (PreH37 : (q <= 31624)) (PreH38 : ((0 : Int) <= ans)) (PreH39 : (ans <= n)) (PreH40 : (((q - 1) * (q - 1)) <= mx_3)) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH43 : (CopyMaxState original copied n mx_3)) (PreH44 : (LcmPrefixState copied n mx_3 all_2)) (PreH45 : (Permutation copied sorted)) (PreH46 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH47 : (a_2 ≠ (0 : Int))) (PreH48 : (n = ((@Zlength Int) (original)))) (PreH49 : (((@Zlength Int) (copied)) = n)) (PreH50 : (((@Zlength Int) (sorted)) = n)) (PreH51 : (1 <= n)) (PreH52 : (n <= 2000)) (PreH53 : (1 <= all)) (PreH54 : (all <= 1000000000)) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH56 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH57 : (CopyMaxState original copied n all)) (PreH58 : (LcmPrefixState copied n all all)) (PreH59 : (Permutation copied sorted)) (PreH60 : (Permutation copied sorted)) (PreH61 : (((@Zlength Int) (sorted)) = n)) (PreH62 : (all = mx_2)) (PreH63 : (i >= n)) (PreH64 : (a_2 ≠ (0 : Int))) (PreH65 : (n = ((@Zlength Int) (original)))) (PreH66 : (((@Zlength Int) (copied)) = n)) (PreH67 : (1 <= n)) (PreH68 : (n <= 2000)) (PreH69 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH70 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH71 : (1 <= mx_2)) (PreH72 : (mx_2 <= 1000000000)) (PreH73 : ((0 : Int) <= i)) (PreH74 : (i <= n)) (PreH75 : (1 <= all)) (PreH76 : (all <= (mx_2 + 1))) (PreH77 : (CopyMaxState original copied n mx_2)) (PreH78 : (LcmPrefixState copied i mx_2 all)) (PreH79 : (finished_i >= n)) (PreH80 : (a ≠ (0 : Int))) (PreH81 : (n = ((@Zlength Int) (original)))) (PreH82 : (1 <= n)) (PreH83 : (n <= 2000)) (PreH84 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH85 : ((0 : Int) <= finished_i)) (PreH86 : (finished_i <= n)) (PreH87 : ((0 : Int) <= mx)) (PreH88 : (mx <= 1000000000)) (PreH89 : (CopyMaxState original copied finished_i mx)) (PreH90 : (retval ≠ (0 : Int))) (PreH91 : (original = input_values)) (PreH92 : (n = ((@Zlength Int) (original)))) (PreH93 : (1 <= n)) (PreH94 : (n <= 2000)) (PreH95 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorBestState input_values mx_4 (q_2 + 1) (0 : Int) ans_2) ” &&
  “ ((((q_2 + 1) - 1) * ((q_2 + 1) - 1)) <= mx_4) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_14_1 := by
  change canonical_solver_entail_wit_14_1
  unfold canonical_solver_entail_wit_14_1
  right
  intro input_values n original copied finished_i sorted retval a mx_5 base mx_4 i mx a_3 mx_3 all_2 q_2 ans_2 a_2 mx_2 all q z ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95
  subst input_values
  rw[rem_eq_mod mx_2 q (by omega)] at H14
  intro state hh
  exact ⟨best_advance original mx_2 q z ans H11 (Or.inl ⟨H14,H13,H1⟩) H24,by simpa only[Int.add_sub_cancel] using H13,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_2 : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) ≠ (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n original)
  ** (intArray.full a_3 n sorted)
|--
  “ (a_3 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= mx_3) ” &&
  “ (mx_3 <= 1000000000) ” &&
  “ (all_2 = mx_3) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= 31624) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ((((q + 1) - 1) * ((q + 1) - 1)) <= mx_3) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n mx_3) ” &&
  “ (LcmPrefixState copied n mx_3 all_2) ” &&
  “ (Permutation copied sorted) ” &&
  “ (DivisorBestState original mx_3 (q + 1) (0 : Int) ans) ” &&
  “ (a_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (original))) ” &&
  “ (((@Zlength Int) (copied)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= all) ” &&
  “ (all <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (CopyMaxState original copied n all) ” &&
  “ (LcmPrefixState copied n all all) ” &&
  “ (Permutation copied sorted) ” &&
  “ (Permutation copied sorted) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (all = mx_2) ” &&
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
  ** (intArray.full a_3 n sorted)
) ∨
(
forall (input_values : (List Int)) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) ,
forall (PreH1 : ((Z.rem mx_3 q) ≠ (0 : Int))) (PreH2 : ((q * q) <= mx_3)) (PreH3 : (a_3 ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (original)))) (PreH5 : (((@Zlength Int) (copied)) = n)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 2000)) (PreH9 : (1 <= mx_3)) (PreH10 : (mx_3 <= 1000000000)) (PreH11 : (all_2 = mx_3)) (PreH12 : (1 <= q)) (PreH13 : (q <= 31624)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= n)) (PreH16 : (((q - 1) * (q - 1)) <= mx_3)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH19 : (CopyMaxState original copied n mx_3)) (PreH20 : (LcmPrefixState copied n mx_3 all_2)) (PreH21 : (Permutation copied sorted)) (PreH22 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH23 : (a_2 ≠ (0 : Int))) (PreH24 : (n = ((@Zlength Int) (original)))) (PreH25 : (((@Zlength Int) (copied)) = n)) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (1 <= n)) (PreH28 : (n <= 2000)) (PreH29 : (1 <= all)) (PreH30 : (all <= 1000000000)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH33 : (CopyMaxState original copied n all)) (PreH34 : (LcmPrefixState copied n all all)) (PreH35 : (Permutation copied sorted)) (PreH36 : (Permutation copied sorted)) (PreH37 : (((@Zlength Int) (sorted)) = n)) (PreH38 : (all = mx_2)) (PreH39 : (i >= n)) (PreH40 : (a_2 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (1 <= n)) (PreH44 : (n <= 2000)) (PreH45 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH47 : (1 <= mx_2)) (PreH48 : (mx_2 <= 1000000000)) (PreH49 : ((0 : Int) <= i)) (PreH50 : (i <= n)) (PreH51 : (1 <= all)) (PreH52 : (all <= (mx_2 + 1))) (PreH53 : (CopyMaxState original copied n mx_2)) (PreH54 : (LcmPrefixState copied i mx_2 all)) (PreH55 : (finished_i >= n)) (PreH56 : (a ≠ (0 : Int))) (PreH57 : (n = ((@Zlength Int) (original)))) (PreH58 : (1 <= n)) (PreH59 : (n <= 2000)) (PreH60 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH61 : ((0 : Int) <= finished_i)) (PreH62 : (finished_i <= n)) (PreH63 : ((0 : Int) <= mx)) (PreH64 : (mx <= 1000000000)) (PreH65 : (CopyMaxState original copied finished_i mx)) (PreH66 : (retval ≠ (0 : Int))) (PreH67 : (original = input_values)) (PreH68 : (n = ((@Zlength Int) (original)))) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (DivisorBestState input_values mx_3 (q + 1) (0 : Int) ans) ” &&
  “ ((((q + 1) - 1) * ((q + 1) - 1)) <= mx_3) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_entail_wit_14_2 := by
  change canonical_solver_entail_wit_14_2
  unfold canonical_solver_entail_wit_14_2
  right
  intro input_values n original copied finished_i sorted retval a mx_4 base mx_3 i mx a_2 mx_2 all q ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71
  subst input_values
  rw[rem_eq_mod mx_2 q (by omega)] at H1
  intro state hh
  exact ⟨best_advance original mx_2 q 0 ans H12 (Or.inr ⟨H1,rfl⟩) H22,by simpa only[Int.add_sub_cancel] using H2,hh.2⟩

private noncomputable def canonical_solver_partial_solve_wit_6_pure : Prop :=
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

private noncomputable def canonical_solver_partial_solve_wit_18_pure : Prop :=
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH2 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH3 : (i_2 < n)) (PreH4 : (a_5 ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (original)))) (PreH6 : (((@Zlength Int) (copied)) = n)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2000)) (PreH10 : (1 <= mx_5)) (PreH11 : (mx_5 <= 1000000000)) (PreH12 : (all_4 = mx_5)) (PreH13 : (1 <= q_3)) (PreH14 : (q_3 <= 31623)) (PreH15 : ((q_3 * q_3) <= mx_5)) (PreH16 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH17 : ((0 : Int) <= z_2)) (PreH18 : (z_2 < 2)) (PreH19 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH20 : (1 <= d)) (PreH21 : (d <= mx_5)) (PreH22 : ((0 : Int) <= ans_3)) (PreH23 : (ans_3 <= n)) (PreH24 : ((0 : Int) <= i_2)) (PreH25 : (i_2 <= n)) (PreH26 : ((0 : Int) <= present)) (PreH27 : (present <= 1)) (PreH28 : ((0 : Int) <= count)) (PreH29 : (count <= i_2)) (PreH30 : (1 <= l)) (PreH31 : (l <= (d + 1))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH34 : (CopyMaxState original copied n mx_5)) (PreH35 : (LcmPrefixState copied n mx_5 all_4)) (PreH36 : (Permutation copied sorted)) (PreH37 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH38 : (DivisorScanState sorted d i_2 present count l)) (PreH39 : (z < 2)) (PreH40 : (a_4 ≠ (0 : Int))) (PreH41 : (n = ((@Zlength Int) (original)))) (PreH42 : (((@Zlength Int) (copied)) = n)) (PreH43 : (((@Zlength Int) (sorted)) = n)) (PreH44 : (1 <= n)) (PreH45 : (n <= 2000)) (PreH46 : (1 <= mx_4)) (PreH47 : (mx_4 <= 1000000000)) (PreH48 : (all_3 = mx_4)) (PreH49 : (1 <= q_2)) (PreH50 : (q_2 <= 31623)) (PreH51 : ((q_2 * q_2) <= mx_4)) (PreH52 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH53 : ((0 : Int) <= z)) (PreH54 : (z <= 2)) (PreH55 : ((0 : Int) <= ans_2)) (PreH56 : (ans_2 <= n)) (PreH57 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH58 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH59 : (CopyMaxState original copied n mx_4)) (PreH60 : (LcmPrefixState copied n mx_4 all_3)) (PreH61 : (Permutation copied sorted)) (PreH62 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH63 : ((Z.rem mx_3 q) = (0 : Int))) (PreH64 : ((q * q) <= mx_3)) (PreH65 : (a_3 ≠ (0 : Int))) (PreH66 : (n = ((@Zlength Int) (original)))) (PreH67 : (((@Zlength Int) (copied)) = n)) (PreH68 : (((@Zlength Int) (sorted)) = n)) (PreH69 : (1 <= n)) (PreH70 : (n <= 2000)) (PreH71 : (1 <= mx_3)) (PreH72 : (mx_3 <= 1000000000)) (PreH73 : (all_2 = mx_3)) (PreH74 : (1 <= q)) (PreH75 : (q <= 31624)) (PreH76 : ((0 : Int) <= ans)) (PreH77 : (ans <= n)) (PreH78 : (((q - 1) * (q - 1)) <= mx_3)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_3)) (PreH82 : (LcmPrefixState copied n mx_3 all_2)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH85 : (a_2 ≠ (0 : Int))) (PreH86 : (n = ((@Zlength Int) (original)))) (PreH87 : (((@Zlength Int) (copied)) = n)) (PreH88 : (((@Zlength Int) (sorted)) = n)) (PreH89 : (1 <= n)) (PreH90 : (n <= 2000)) (PreH91 : (1 <= all)) (PreH92 : (all <= 1000000000)) (PreH93 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH94 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH95 : (CopyMaxState original copied n all)) (PreH96 : (LcmPrefixState copied n all all)) (PreH97 : (Permutation copied sorted)) (PreH98 : (Permutation copied sorted)) (PreH99 : (((@Zlength Int) (sorted)) = n)) (PreH100 : (all = mx_2)) (PreH101 : (i >= n)) (PreH102 : (a_2 ≠ (0 : Int))) (PreH103 : (n = ((@Zlength Int) (original)))) (PreH104 : (((@Zlength Int) (copied)) = n)) (PreH105 : (1 <= n)) (PreH106 : (n <= 2000)) (PreH107 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH108 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH109 : (1 <= mx_2)) (PreH110 : (mx_2 <= 1000000000)) (PreH111 : ((0 : Int) <= i)) (PreH112 : (i <= n)) (PreH113 : (1 <= all)) (PreH114 : (all <= (mx_2 + 1))) (PreH115 : (CopyMaxState original copied n mx_2)) (PreH116 : (LcmPrefixState copied i mx_2 all)) (PreH117 : (finished_i >= n)) (PreH118 : (a ≠ (0 : Int))) (PreH119 : (n = ((@Zlength Int) (original)))) (PreH120 : (1 <= n)) (PreH121 : (n <= 2000)) (PreH122 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH123 : ((0 : Int) <= finished_i)) (PreH124 : (finished_i <= n)) (PreH125 : ((0 : Int) <= mx)) (PreH126 : (mx <= 1000000000)) (PreH127 : (CopyMaxState original copied finished_i mx)) (PreH128 : (retval ≠ (0 : Int))) (PreH129 : (original = input_values)) (PreH130 : (n = ((@Zlength Int) (original)))) (PreH131 : (1 <= n)) (PreH132 : (n <= 2000)) (PreH133 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ ((Znth i_2 sorted (0 : Int)) <= d) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (original : (List Int)) (copied : (List Int)) (finished_i : Int) (sorted : (List Int)) (retval : Int) (a : Int) (mx : Int) (a_2 : Int) (mx_2 : Int) (i : Int) (all : Int) (a_3 : Int) (mx_3 : Int) (all_2 : Int) (q : Int) (ans : Int) (a_4 : Int) (mx_4 : Int) (all_3 : Int) (q_2 : Int) (z : Int) (ans_2 : Int) (a_5 : Int) (mx_5 : Int) (all_4 : Int) (q_3 : Int) (z_2 : Int) (d : Int) (ans_3 : Int) (i_2 : Int) (present : Int) (count : Int) (l : Int) ,
forall (PreH1 : (l <= 9223372036854775807)) (PreH2 : (all_4 <= 9223372036854775807)) (PreH3 : (l >= (-9223372036854775808))) (PreH4 : (all_4 >= (-9223372036854775808))) (PreH5 : ((count + 1) <= INT_MAX)) (PreH6 : (present <= INT_MAX)) (PreH7 : (i_2 <= INT_MAX)) (PreH8 : (ans_3 <= INT_MAX)) (PreH9 : (d <= INT_MAX)) (PreH10 : (z_2 <= INT_MAX)) (PreH11 : (q_3 <= INT_MAX)) (PreH12 : (mx_5 <= INT_MAX)) (PreH13 : (n <= INT_MAX)) (PreH14 : ((count + 1) >= INT_MIN)) (PreH15 : (present >= INT_MIN)) (PreH16 : (i_2 >= INT_MIN)) (PreH17 : (ans_3 >= INT_MIN)) (PreH18 : (d >= INT_MIN)) (PreH19 : (z_2 >= INT_MIN)) (PreH20 : (q_3 >= INT_MIN)) (PreH21 : (mx_5 >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : ((Z.rem d (Znth i_2 sorted (0 : Int))) = (0 : Int))) (PreH24 : ((Znth i_2 sorted (0 : Int)) ≠ d)) (PreH25 : (i_2 < n)) (PreH26 : (a_5 ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (original)))) (PreH28 : (((@Zlength Int) (copied)) = n)) (PreH29 : (((@Zlength Int) (sorted)) = n)) (PreH30 : (1 <= n)) (PreH31 : (n <= 2000)) (PreH32 : (1 <= mx_5)) (PreH33 : (mx_5 <= 1000000000)) (PreH34 : (all_4 = mx_5)) (PreH35 : (1 <= q_3)) (PreH36 : (q_3 <= 31623)) (PreH37 : ((q_3 * q_3) <= mx_5)) (PreH38 : ((Z.rem mx_5 q_3) = (0 : Int))) (PreH39 : ((0 : Int) <= z_2)) (PreH40 : (z_2 < 2)) (PreH41 : (d = (Znth z_2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))) (0 : Int)))) (PreH42 : (1 <= d)) (PreH43 : (d <= mx_5)) (PreH44 : ((0 : Int) <= ans_3)) (PreH45 : (ans_3 <= n)) (PreH46 : ((0 : Int) <= i_2)) (PreH47 : (i_2 <= n)) (PreH48 : ((0 : Int) <= present)) (PreH49 : (present <= 1)) (PreH50 : ((0 : Int) <= count)) (PreH51 : (count <= i_2)) (PreH52 : (1 <= l)) (PreH53 : (l <= (d + 1))) (PreH54 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH55 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH56 : (CopyMaxState original copied n mx_5)) (PreH57 : (LcmPrefixState copied n mx_5 all_4)) (PreH58 : (Permutation copied sorted)) (PreH59 : (DivisorBestState original mx_5 q_3 z_2 ans_3)) (PreH60 : (DivisorScanState sorted d i_2 present count l)) (PreH61 : (z < 2)) (PreH62 : (a_4 ≠ (0 : Int))) (PreH63 : (n = ((@Zlength Int) (original)))) (PreH64 : (((@Zlength Int) (copied)) = n)) (PreH65 : (((@Zlength Int) (sorted)) = n)) (PreH66 : (1 <= n)) (PreH67 : (n <= 2000)) (PreH68 : (1 <= mx_4)) (PreH69 : (mx_4 <= 1000000000)) (PreH70 : (all_3 = mx_4)) (PreH71 : (1 <= q_2)) (PreH72 : (q_2 <= 31623)) (PreH73 : ((q_2 * q_2) <= mx_4)) (PreH74 : ((Z.rem mx_4 q_2) = (0 : Int))) (PreH75 : ((0 : Int) <= z)) (PreH76 : (z <= 2)) (PreH77 : ((0 : Int) <= ans_2)) (PreH78 : (ans_2 <= n)) (PreH79 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH80 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH81 : (CopyMaxState original copied n mx_4)) (PreH82 : (LcmPrefixState copied n mx_4 all_3)) (PreH83 : (Permutation copied sorted)) (PreH84 : (DivisorBestState original mx_4 q_2 z ans_2)) (PreH85 : ((Z.rem mx_3 q) = (0 : Int))) (PreH86 : ((q * q) <= mx_3)) (PreH87 : (a_3 ≠ (0 : Int))) (PreH88 : (n = ((@Zlength Int) (original)))) (PreH89 : (((@Zlength Int) (copied)) = n)) (PreH90 : (((@Zlength Int) (sorted)) = n)) (PreH91 : (1 <= n)) (PreH92 : (n <= 2000)) (PreH93 : (1 <= mx_3)) (PreH94 : (mx_3 <= 1000000000)) (PreH95 : (all_2 = mx_3)) (PreH96 : (1 <= q)) (PreH97 : (q <= 31624)) (PreH98 : ((0 : Int) <= ans)) (PreH99 : (ans <= n)) (PreH100 : (((q - 1) * (q - 1)) <= mx_3)) (PreH101 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH102 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH103 : (CopyMaxState original copied n mx_3)) (PreH104 : (LcmPrefixState copied n mx_3 all_2)) (PreH105 : (Permutation copied sorted)) (PreH106 : (DivisorBestState original mx_3 q (0 : Int) ans)) (PreH107 : (a_2 ≠ (0 : Int))) (PreH108 : (n = ((@Zlength Int) (original)))) (PreH109 : (((@Zlength Int) (copied)) = n)) (PreH110 : (((@Zlength Int) (sorted)) = n)) (PreH111 : (1 <= n)) (PreH112 : (n <= 2000)) (PreH113 : (1 <= all)) (PreH114 : (all <= 1000000000)) (PreH115 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH116 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH117 : (CopyMaxState original copied n all)) (PreH118 : (LcmPrefixState copied n all all)) (PreH119 : (Permutation copied sorted)) (PreH120 : (Permutation copied sorted)) (PreH121 : (((@Zlength Int) (sorted)) = n)) (PreH122 : (all = mx_2)) (PreH123 : (i >= n)) (PreH124 : (a_2 ≠ (0 : Int))) (PreH125 : (n = ((@Zlength Int) (original)))) (PreH126 : (((@Zlength Int) (copied)) = n)) (PreH127 : (1 <= n)) (PreH128 : (n <= 2000)) (PreH129 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH130 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k copied (0 : Int))) ∧ ((Znth k copied (0 : Int)) <= 1000000000)))) (PreH131 : (1 <= mx_2)) (PreH132 : (mx_2 <= 1000000000)) (PreH133 : ((0 : Int) <= i)) (PreH134 : (i <= n)) (PreH135 : (1 <= all)) (PreH136 : (all <= (mx_2 + 1))) (PreH137 : (CopyMaxState original copied n mx_2)) (PreH138 : (LcmPrefixState copied i mx_2 all)) (PreH139 : (finished_i >= n)) (PreH140 : (a ≠ (0 : Int))) (PreH141 : (n = ((@Zlength Int) (original)))) (PreH142 : (1 <= n)) (PreH143 : (n <= 2000)) (PreH144 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) (PreH145 : ((0 : Int) <= finished_i)) (PreH146 : (finished_i <= n)) (PreH147 : ((0 : Int) <= mx)) (PreH148 : (mx <= 1000000000)) (PreH149 : (CopyMaxState original copied finished_i mx)) (PreH150 : (retval ≠ (0 : Int))) (PreH151 : (original = input_values)) (PreH152 : (n = ((@Zlength Int) (original)))) (PreH153 : (1 <= n)) (PreH154 : (n <= 2000)) (PreH155 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 1000000000)))) ,
  (intArray.full a_5 n sorted)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a_5))
  ** ((( &( "mx" ) )) # Int |-> (mx_5))
  ** ((( &( "all" ) )) # Int64 |-> (all_4))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "z" ) )) # Int |-> (z_2))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "ans" ) )) # Int |-> (ans_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "present" ) )) # Int |-> (present))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** (intArray.full input n original)
  ** (intArray.full ( &( "ds" ) ) 2 (q_3 :: ((Z.quot mx_5 q_3) :: (@List.nil Int))))
|--
  “ ((Znth i_2 sorted (0 : Int)) <= d) ”
)


theorem proof_of_solver_partial_solve_wit_18_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_goal.solver_partial_solve_wit_18_pure := by
  change canonical_solver_partial_solve_wit_18_pure
  unfold canonical_solver_partial_solve_wit_18_pure
  right
  intro input_values input n original copied finished_i sorted retval a mx_6 base mx_5 i_2 mx a_4 mx_4 all_3 q_3 ans_3 a_3 mx_3 all_2 q_2 z_2 ans_2 a_2 mx_2 all q z d ans i present count l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82 H83 H84 H85 H86 H87 H88 H89 H90 H91 H92 H93 H94 H95 H96 H97 H98 H99 H100 H101 H102 H103 H104 H105 H106 H107 H108 H109 H110 H111 H112 H113 H114 H115 H116 H117 H118 H119 H120 H121 H122 H123 H124 H125 H126 H127 H128 H129 H130 H131 H132 H133 H134 H135 H136 H137 H138 H139 H140 H141 H142 H143 H144 H145 H146 H147 H148 H149 H150 H151 H152 H153 H154 H155
  rw[rem_eq_mod d _ (by omega)] at H23
  have hd:Znth i sorted 0∣d:=Int.dvd_of_emod_eq_zero H23
  intro state hh
  exact Int.le_of_dvd (by omega) hd

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_proof_manual
