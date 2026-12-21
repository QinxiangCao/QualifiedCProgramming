import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem zero_profile (values keys:List Int) : FrequencyProfile values 0 0 keys (repeat_Z (0:Int) (Zlength keys)) := by
  exact frequency_profile_zero values keys 0 ⟨by omega,Zlength_nonneg values⟩
private theorem zero_length (keys:List Int) : Zlength (repeat_Z (0:Int) (Zlength keys))=Zlength keys := (zero_profile [] keys).1
private theorem current_key (values keys:List Int) (i r:Int) (hu:UniqueKeys values keys)
    (hi:0≤i ∧ i<Zlength values) (hl:LowerBoundResult keys (Znth i values 0) r) : KeyAt keys (Znth i values 0) r := by
  rcases hu.2.1 i hi with ⟨j,hj,he⟩
  exact lower_key keys _ r hl ⟨j,hj,he.symm⟩ hu.1

private noncomputable def canonical_cmp_ll_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ (CompareResult vx vy ((0 : Int) - (0 : Int))) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy ((0 : Int) - (0 : Int))) ”
  &&  emp
)

theorem proof_of_cmp_ll_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.cmp_ll_return_wit_1 := by
  change canonical_cmp_ll_return_wit_1
  unfold canonical_cmp_ll_return_wit_1
  right
  intro vx vy H1 H2 state hh
  exact ⟨Or.inr (Or.inl ⟨by omega,rfl⟩),hh.2⟩

private noncomputable def canonical_cmp_ll_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ (CompareResult vx vy ((0 : Int) - 1)) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy ((0 : Int) - 1)) ”
  &&  emp
)

theorem proof_of_cmp_ll_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.cmp_ll_return_wit_2 := by
  change canonical_cmp_ll_return_wit_2
  unfold canonical_cmp_ll_return_wit_2
  right
  intro vx vy H1 H2 state hh
  exact ⟨Or.inl ⟨H1,rfl⟩,hh.2⟩

private noncomputable def canonical_cmp_ll_return_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (vx : Int) (vy : Int) (x : Int) (y : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
|--
  “ (CompareResult vx vy (1 - (0 : Int))) ”
  &&  ((x) # Int64 |-> (vx))
  ** ((y) # Int64 |-> (vy))
) ∨
(
forall (vx : Int) (vy : Int) ,
forall (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)) ,
  TT && emp 
|--
  “ (CompareResult vx vy (1 - (0 : Int))) ”
  &&  emp
)

theorem proof_of_cmp_ll_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.cmp_ll_return_wit_3 := by
  change canonical_cmp_ll_return_wit_3
  unfold canonical_cmp_ll_return_wit_3
  right
  intro vx vy H1 H2 state hh
  exact ⟨Or.inr (Or.inr ⟨H2,rfl⟩),hh.2⟩

private noncomputable def canonical_lower_bound_ll_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values)) ,
  (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), (((n <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values)) ,
  TT && emp 
|--
  “ forall (i : Int), (((n <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i values (0 : Int)) < x)) ”
  &&  emp
)

theorem proof_of_lower_bound_ll_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.lower_bound_ll_entail_wit_1 := by
  change canonical_lower_bound_ll_entail_wit_1
  unfold canonical_lower_bound_ll_entail_wit_1
  right
  intro values n x H1 H2 H3 H4 state hh
  exact ⟨(fun j hj=>by omega),(fun j hj=>by omega),hh.2⟩

private noncomputable def canonical_lower_bound_ll_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  ((( &( "m" ) )) # Int |-> ((Z.quot (l + r) 2)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
|--
  “ ((0 : Int) <= (Z.quot (l + r) 2)) ” &&
  “ ((Z.quot (l + r) 2) < n) ” &&
  “ (x <= 9223372036854775807) ” &&
  “ (x >= (-9223372036854775808)) ” &&
  “ (r <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (r >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (l < r) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  ((( &( "m" ) )) # Int |-> ((Z.quot (l + r) 2)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (x <= 9223372036854775807)) (PreH2 : (x >= (-9223372036854775808))) (PreH3 : (r <= INT_MAX)) (PreH4 : (l <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Z.quot (l + r) 2) <= INT_MAX)) (PreH7 : (r >= INT_MIN)) (PreH8 : (l >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((Z.quot (l + r) 2) >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Int) (values)))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 200000)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH20 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  TT && emp 
|--
  “ ((Z.quot (l + r) 2) < n) ” &&
  “ ((0 : Int) <= (Z.quot (l + r) 2)) ”
  &&  emp
)

theorem proof_of_lower_bound_ll_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.lower_bound_ll_entail_wit_2 := by
  change canonical_lower_bound_ll_entail_wit_2
  unfold canonical_lower_bound_ll_entail_wit_2
  right
  intro values n x l r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hm:=midpoint l r H15 H11
  exact ⟨(by change _<n;omega),(by change 0≤_;omega),hh.2⟩

private noncomputable def canonical_lower_bound_ll_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) < x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= ((Z.quot (l + r) 2) + 1)) ” &&
  “ (((Z.quot (l + r) 2) + 1) <= r) ” &&
  “ (r <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((Z.quot (l + r) 2) + 1))) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) < x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((Z.quot (l + r) 2) + 1))) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ (((Z.quot (l + r) 2) + 1) <= r) ”
  &&  emp
)

theorem proof_of_lower_bound_ll_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.lower_bound_ll_entail_wit_3_1 := by
  change canonical_lower_bound_ll_entail_wit_3_1
  unfold canonical_lower_bound_ll_entail_wit_3_1
  right
  intro values n x l r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  simp only[Int.sub_zero] at H1
  have hm:=midpoint l r H16 H12
  have hp:=lower_left values x _ H19 ⟨H2,by omega⟩ H1
  exact ⟨hp,(by change _≤r;omega),hh.2⟩

private noncomputable def canonical_lower_bound_ll_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) >= x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= (Z.quot (l + r) 2)) ” &&
  “ ((Z.quot (l + r) 2) <= n) ” &&
  “ (increasing values) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x)) ” &&
  “ forall (i : Int), ((((Z.quot (l + r) 2) <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : ((Znth ((Z.quot (l + r) 2) - (0 : Int)) values (0 : Int)) >= x)) (PreH2 : ((0 : Int) <= (Z.quot (l + r) 2))) (PreH3 : ((Z.quot (l + r) 2) < n)) (PreH4 : (x <= 9223372036854775807)) (PreH5 : (x >= (-9223372036854775808))) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 200000)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH21 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((Z.quot (l + r) 2) <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int)))) ” &&
  “ (l <= (Z.quot (l + r) 2)) ”
  &&  emp
)

theorem proof_of_lower_bound_ll_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.lower_bound_ll_entail_wit_3_2 := by
  change canonical_lower_bound_ll_entail_wit_3_2
  unfold canonical_lower_bound_ll_entail_wit_3_2
  right
  intro values n x l r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  simp only[Int.sub_zero] at H1
  have hm:=midpoint l r H16 H12
  have hp:=lower_right values x _ H19 ⟨H2,by omega⟩ H1
  exact ⟨(fun j hj=>hp j (by omega)),hm.1,hh.2⟩

private noncomputable def canonical_lower_bound_ll_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
|--
  “ ((0 : Int) <= l) ” &&
  “ (l <= n) ” &&
  “ (LowerBoundResult values x l) ”
  &&  (naive_C_Rules.Int64Array.seg a (0 : Int) n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (l : Int) (r : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < l)) -> ((Znth i values (0 : Int)) < x))) (PreH10 : forall (i : Int), (((r <= i) ∧ (i < n)) -> (x <= (Znth i values (0 : Int))))) ,
  TT && emp 
|--
  “ (LowerBoundResult values x l) ”
  &&  emp
)

theorem proof_of_lower_bound_ll_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.lower_bound_ll_return_wit_1 := by
  change canonical_lower_bound_ll_return_wit_1
  unfold canonical_lower_bound_ll_return_wit_1
  right
  intro values n x l r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  exact ⟨⟨⟨H5,by omega⟩,H9,(fun j hj=>H10 j (by omega))⟩,hh.2⟩

private noncomputable def canonical_solver_safety_wit_32 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ”
)

theorem proof_of_solver_safety_wit_32 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_safety_wit_32 := by
  change canonical_solver_safety_wit_32
  unfold canonical_solver_safety_wit_32
  right
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 state hh
  simp only[Int.sub_zero] at H1 H3
  have hu:=unique_perm values sorted keys H32 H34
  have hl:KeyAt keys (Z.quot (Znth i values 0) k) retval := ⟨⟨H8,by omega⟩,H3⟩
  have hr:KeyAt keys (Znth i values 0*k) retval_2 := ⟨⟨H5,by omega⟩,H1⟩
  have ha:=next_count_hit values keys left_data right_data k i ans ix retval retval_2 hu H40 ⟨H23,by omega⟩ (by omega) H39 H11 hl hr
  have hb:=answer_machine_bound k values (i+1) (by omega)
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_safety_wit_33 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  “ (((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "ri" ) )) # Int |-> (retval_2))
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  “ (((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_33 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_safety_wit_33 := by
  change canonical_solver_safety_wit_33
  unfold canonical_solver_safety_wit_33
  right
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 state hh
  simp only[Int.sub_zero] at H1 H3
  have hu:=unique_perm values sorted keys H32 H34
  have hl:KeyAt keys (Z.quot (Znth i values 0) k) retval := ⟨⟨H8,by omega⟩,H3⟩
  have hr:KeyAt keys (Znth i values 0*k) retval_2 := ⟨⟨H5,by omega⟩,H1⟩
  have ha:=next_count_hit values keys left_data right_data k i ans ix retval retval_2 hu H40 ⟨H23,by omega⟩ (by omega) H39 H11 hl hr
  have hb:=answer_machine_bound k values (i+1) (by omega)
  have hf:=frequency_profile_remove values keys right_data i (Zlength values) ix hu H40.2.1 H39 (by omega)
  have hright:=profile_bounds values keys _ (i+1) (Zlength values) hf retval_2 hr.1
  have hleft:=H43 retval ⟨H8,H4⟩
  have hn:0≤Znth retval left_data 0*Znth retval_2 (replace_Znth ix (Znth ix right_data 0-1) right_data) 0 := mul_nonneg hleft.1 hright.1
  constructor <;> change _≤_ <;> omega

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_1
  right
  intro values n k retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 state hh
  exact ⟨rfl, rfl, hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (naive_C_Rules.Int64Array.seg vals (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg vals (i + 1) n)
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg a (i + 1) n)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg a (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (values)))
  ** (naive_C_Rules.Int64Array.undef_seg a (i + 1) n)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (values)))
  ** (naive_C_Rules.Int64Array.undef_seg vals (i + 1) n)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (values))) ” &&
  “ ((((@sublist Int) ((0 : Int)) (i) (values)) ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (values))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro values n k a vals i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have he:=(prefix_snoc values i ⟨H10,by omega⟩).symm
  exact ⟨he,he,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg a (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (naive_C_Rules.Int64Array.undef_seg a i n)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (values)))
  ** (naive_C_Rules.Int64Array.undef_seg vals i n)
|--
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full vals n values)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (a : Int) (vals : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) (i) (values)) = values) ” &&
  “ (((@sublist Int) ((0 : Int)) (i) (values)) = values) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro values n k a vals i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have he:i=Zlength values := by omega
  rw[he]
  exact ⟨sublist_self values _ rfl,sublist_self values _ rfl,hh.2⟩

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_4
  right
  intro values n k a vals sorted H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  exact ⟨compression_initial sorted, hh.2.1⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  (naive_C_Rules.Int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  EX sorted_2 : (List Int), EX storage_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (storage_2)) = n) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (un + 1)) ” &&
  “ ((un + 1) <= (i + 1)) ” &&
  “ (CompressionState sorted_2 (i + 1) (un + 1) storage_2) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full vals n storage_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (storage)) = n)) (PreH13 : (Permutation values sorted)) (PreH14 : (increasing sorted)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage)) ,
  TT && emp 
|--
  “ (CompressionState values ((0 : Int) + 1) (un + 1) ((@replace_Znth Int) (un) ((Znth (0 : Int) storage (0 : Int))) (storage))) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (un) ((Znth (0 : Int) storage (0 : Int))) (storage)))) = n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  left
  intro values input n k sorted storage a vals i un H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  subst i
  have hc:=compression_append sorted storage 0 un H19 ⟨by omega,by omega⟩ H14 (Or.inl rfl)
  have hlen:=hc.2.2.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (un) ((Znth (0 : Int) storage (0 : Int))) (storage)))) = ((@Zlength Int) (values)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    (((0 : Int) <= ((0 : Int) + 1))) ∧
    ((((0 : Int) + 1) <= ((@Zlength Int) (values)))) ∧
    (((0 : Int) <= (un + 1))) ∧
    (((un + 1) <= ((0 : Int) + 1))) ∧
    ((CompressionState sorted ((0 : Int) + 1) (un + 1) ((@replace_Znth Int) (un) ((Znth (0 : Int) storage (0 : Int))) (storage)))) ∧ True := by
    exact ⟨(by change _ = _;omega),(by change _ = _;omega),H13,H14,hc.1.1,(by change _≤_;omega),hc.2.1.1,hc.2.1.2,hc,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9⟩
  Exists sorted (replace_Znth un (Znth 0 storage 0) storage)
  entailer!

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (naive_C_Rules.Int64Array.full vals n ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  EX sorted_2 : (List Int), EX storage_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (storage_2)) = n) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (un + 1)) ” &&
  “ ((un + 1) <= (i + 1)) ” &&
  “ (CompressionState sorted_2 (i + 1) (un + 1) storage_2) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full vals n storage_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) ≠ (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  TT && emp 
|--
  “ (CompressionState values (i + 1) (un + 1) ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage))) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))) = n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  left
  intro values input n k sorted storage a vals i un H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hc:=compression_append sorted storage i un H20 ⟨by omega,by omega⟩ H15 (Or.inr H1)
  have hlen:=hc.2.2.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))) = ((@Zlength Int) (values)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    (((0 : Int) <= (un + 1))) ∧
    (((un + 1) <= (i + 1))) ∧
    ((CompressionState sorted (i + 1) (un + 1) ((@replace_Znth Int) (un) ((Znth i storage (0 : Int))) (storage)))) ∧ True := by
    exact ⟨(by change _ = _;omega),(by change _ = _;omega),H14,H15,hc.1.1,(by change _≤_;omega),hc.2.1.1,hc.2.1.2,hc,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9⟩
  Exists sorted (replace_Znth un (Znth i storage 0) storage)
  entailer!

private noncomputable def canonical_solver_entail_wit_5_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  (naive_C_Rules.Int64Array.full vals n storage)
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  EX sorted_2 : (List Int), EX storage_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (storage_2)) = n) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= un) ” &&
  “ (un <= (i + 1)) ” &&
  “ (CompressionState sorted_2 (i + 1) un storage_2) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full vals n storage_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : ((Znth i storage (0 : Int)) = (Znth (i - 1) storage (0 : Int)))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (a ≠ (0 : Int))) (PreH5 : (vals ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (storage)) = n)) (PreH14 : (Permutation values sorted)) (PreH15 : (increasing sorted)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage)) ,
  TT && emp 
|--
  “ (CompressionState values (i + 1) un storage) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_5_3 := by
  change canonical_solver_entail_wit_5_3
  unfold canonical_solver_entail_wit_5_3
  left
  intro values input n k sorted storage a vals i un H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hc:=compression_skip sorted storage i un H20 ⟨by omega,by omega⟩ H1
  have hlen:=hc.2.2.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    ((un <= (i + 1))) ∧
    ((CompressionState sorted (i + 1) un storage)) ∧ True := by
    exact ⟨(by change _ = _;omega),H14,H15,hc.1.1,(by change _≤_;omega),hc.2.1.2,hc,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7⟩
  Exists sorted storage
  entailer!

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (((@Zlength Int) (storage)) = n)) (PreH12 : (Permutation values sorted)) (PreH13 : (increasing sorted)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= un)) (PreH17 : (un <= i)) (PreH18 : (CompressionState sorted i un storage)) ,
  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full vals n storage)
|--
  EX sorted_2 : (List Int), EX keys : (List Int), EX tail : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (storage : (List Int)) (a : Int) (vals : Int) (i : Int) (un : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : (((@Zlength Int) (storage)) = n)) (PreH12 : (Permutation values sorted)) (PreH13 : (increasing sorted)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= un)) (PreH17 : (un <= i)) (PreH18 : (CompressionState sorted i un storage)) ,
  (naive_C_Rules.Int64Array.full vals n storage)
|--
  EX sorted_2 : (List Int), EX keys : (List Int), EX tail : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys)) = un) ” &&
  “ (((@Zlength Int) (tail)) = (n - un)) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro values n k sorted storage a vals i un H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have he:i=Zlength sorted := by omega
  have hu:=H18.2.2.2.1
  rw[he,sublist_self] at hu
  have hv:=unique_perm values sorted (sublist 0 un storage) H12 hu
  have hkl:=prefix_length storage un ⟨H16,by omega⟩
  have htl:=LNDS.slice_length storage un n ⟨H16,by omega⟩ (by omega)
  have hne:=keys_nonempty values _ hv (by omega)
  have hbound:=keys_bounds values _ (-1000000000) 1000000000 hv (fun j hj=>H9 j (by omega))
  have hbound':∀j,0≤j ∧ j<un→-1000000000≤Znth j (sublist 0 un storage) 0 ∧ Znth j (sublist 0 un storage) 0≤1000000000 := fun j hj=>hbound j (by omega)
  sep_apply (naive_C_Rules.Int64Array.full_split_to_seg vals un n storage ⟨H16,by omega⟩)
  Exists sorted (sublist 0 un storage) (sublist un n storage)
  entailer!

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  (naive_C_Rules.Int64Array.full retval_2 un ((@repeat_Z Int) ((0 : Int)) (un)))
  ** (naive_C_Rules.Int64Array.full retval un ((@repeat_Z Int) ((0 : Int)) (un)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data : (List Int), EX right_data : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (RightBuildState values (0 : Int) keys_2 right_data) ” &&
  “ (left_data = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full retval un left_data)
  ** (naive_C_Rules.Int64Array.full retval_2 un right_data)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (a : Int) (vals : Int) (un : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (vals ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (keys)) = un)) (PreH14 : (((@Zlength Int) (tail)) = (n - un))) (PreH15 : (Permutation values sorted)) (PreH16 : (increasing sorted)) (PreH17 : (UniqueKeys sorted keys)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))) (0 : Int)) <= (0 : Int)))) ” &&
  “ (RightBuildState values (0 : Int) keys ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (un)))) = un) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (un)))) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  left
  intro values input n k sorted keys tail a vals un retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hf:=zero_profile values keys
  have hb:=profile_bounds values keys _ 0 0 hf
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))))) = ((@Zlength Int) (keys)))) ∧
    ((((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (0 : Int))) ∧
    (((0 : Int) <= ((@Zlength Int) (values)))) ∧
    ((RightBuildState values (0 : Int) keys ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))) (0 : Int)) <= (0 : Int))))) ∧ True := by
    exact ⟨(by change _ = _;omega),hf.1,hf.1,H15,H16,H17,(by change (0:Int)≤0;omega),(by change 0≤_;omega),hf,(by simpa only[Int.sub_zero] using hb),True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10⟩
  Exists sorted keys tail (repeat_Z (0 : Int) un) (repeat_Z (0 : Int) un)
  entailer!

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.full right un right_data)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < un) ” &&
  “ (KeyAt keys_2 (Znth i values (0 : Int)) retval) ” &&
  “ (RightBuildState values i keys_2 right_data_2) ” &&
  “ (left_data_2 = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= i))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data)) (PreH29 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ (KeyAt keys (Znth i values (0 : Int)) retval) ” &&
  “ (retval < un) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (left_data)) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  have hu:=unique_perm values sorted keys H21 H23
  have hx:=current_key values keys i retval hu ⟨H26,by omega⟩ H3
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    ((retval < ((@Zlength Int) (keys)))) ∧
    ((KeyAt keys (Znth i values (0 : Int)) retval)) ∧ True := by
    exact ⟨(by change _ = _;omega),zero_length keys,H21,H22,H23,hx.1.2,hx,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7⟩
  Exists sorted keys tail left_data right_data
  entailer!

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (RightBuildState values (i + 1) keys_2 right_data_2) ” &&
  “ (left_data_2 = ((@repeat_Z Int) ((0 : Int)) (un))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (i + 1)))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (index : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (vals ≠ (0 : Int))) (PreH3 : (left ≠ (0 : Int))) (PreH4 : (right ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Int) (sorted)) = n)) (PreH15 : (((@Zlength Int) (keys)) = un)) (PreH16 : (((@Zlength Int) (tail)) = (n - un))) (PreH17 : (((@Zlength Int) (left_data)) = un)) (PreH18 : (((@Zlength Int) (right_data)) = un)) (PreH19 : (Permutation values sorted)) (PreH20 : (increasing sorted)) (PreH21 : (UniqueKeys sorted keys)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH24 : ((0 : Int) <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values (0 : Int)) index)) (PreH27 : (RightBuildState values i keys right_data)) (PreH28 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (RightBuildState values (i + 1) keys ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data))) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (left_data)) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i index H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  have hu:=unique_perm values sorted keys H19 H21
  have hf:=frequency_profile_add values keys right_data 0 i index hu H27 H26 (by omega)
  have hb:=profile_bounds values keys _ 0 (i+1) hf
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (((@Zlength Int) (keys)))))) = ((@Zlength Int) (keys)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    ((RightBuildState values (i + 1) keys ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (index) (((Znth index right_data (0 : Int)) + 1)) (right_data)) (0 : Int)) <= (i + 1))))) ∧ True := by
    exact ⟨(by change _ = _;omega),zero_length keys,hf.1,H19,H20,H21,(by change 0≤i+1;omega),(by change i+1≤_;omega),hf,(by simpa only[Int.sub_zero] using hb),True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10⟩
  Exists sorted keys tail left_data (replace_Znth index (Znth index right_data 0 + 1) right_data)
  entailer!

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.full right un right_data)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n * n) * n)) ” &&
  “ (CountingState k values (0 : Int) keys_2 left_data_2 right_data_2 (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (0 : Int)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (0 : Int))))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (((@Zlength Int) (values)) - (0 : Int))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) (un)) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) (un)) (0 : Int)) <= (0 : Int)))) ” &&
  “ (CountingState k values (0 : Int) keys left_data right_data (0 : Int)) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  have he:i=Zlength values := by omega
  rw[he] at H25
  have hz:=zero_profile values keys
  rw[H14] at hz
  have hc:=counting_initial values keys _ right_data k hz H25
  have hbl:=profile_bounds values keys _ 0 0 hz
  have hbr:=profile_bounds values keys right_data 0 (Zlength values) H25
  have hb:0≤(Zlength values*Zlength values)*Zlength values := mul_nonneg (mul_nonneg (Zlength_nonneg values) (Zlength_nonneg values)) (Zlength_nonneg values)
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (0 : Int))) ∧
    (((0 : Int) <= ((@Zlength Int) (values)))) ∧
    (((0 : Int) <= (0 : Int))) ∧
    (((0 : Int) <= ((((@Zlength Int) (values)) * ((@Zlength Int) (values))) * ((@Zlength Int) (values))))) ∧
    ((CountingState k values (0 : Int) keys ((@repeat_Z Int) ((0 : Int)) (un)) right_data (0 : Int))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@repeat_Z Int) ((0 : Int)) (un)) (0 : Int))) ∧ ((Znth j ((@repeat_Z Int) ((0 : Int)) (un)) (0 : Int)) <= (0 : Int))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (((@Zlength Int) (values)) - (0 : Int)))))) ∧ True := by
    exact ⟨(by change _ = _;omega),H18,H19,H20,(by change (0:Int)≤0;omega),(by change 0≤_;omega),(by change (0:Int)≤0;omega),hb,hc,(by simpa only[Int.sub_zero] using hbl),hbr,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11⟩
  Exists sorted keys tail left_data right_data
  entailer!

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.full right un right_data)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < un) ” &&
  “ (KeyAt keys_2 (Znth i values (0 : Int)) retval) ” &&
  “ (CountingState k values i keys_2 left_data_2 right_data_2 ans) ” &&
  “ (1 <= (Znth retval right_data_2 (0 : Int))) ” &&
  “ ((Znth retval right_data_2 (0 : Int)) <= (n - i)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= i))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - i)))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values (0 : Int)) retval)) (PreH4 : (i < n)) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Int) (sorted)) = n)) (PreH17 : (((@Zlength Int) (keys)) = un)) (PreH18 : (((@Zlength Int) (tail)) = (n - un))) (PreH19 : (((@Zlength Int) (left_data)) = un)) (PreH20 : (((@Zlength Int) (right_data)) = un)) (PreH21 : (Permutation values sorted)) (PreH22 : (increasing sorted)) (PreH23 : (UniqueKeys sorted keys)) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= n)) (PreH28 : ((0 : Int) <= ans)) (PreH29 : (ans <= ((n * n) * n))) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ ((Znth retval right_data (0 : Int)) <= (n - i)) ” &&
  “ (1 <= (Znth retval right_data (0 : Int))) ” &&
  “ (KeyAt keys (Znth i values (0 : Int)) retval) ” &&
  “ (retval < un) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hu:=unique_perm values sorted keys H21 H23
  have hx:=current_key values keys i retval hu ⟨H26,by omega⟩ H3
  have hp:=current_positive values keys right_data i retval H30.2.1 (by omega) hx
  have hb:=profile_bounds values keys right_data i (Zlength values) H30.2.1 retval hx.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    ((retval < ((@Zlength Int) (keys)))) ∧
    ((KeyAt keys (Znth i values (0 : Int)) retval)) ∧
    ((1 <= (Znth retval right_data (0 : Int)))) ∧
    (((Znth retval right_data (0 : Int)) <= (((@Zlength Int) (values)) - i))) ∧ True := by
    exact ⟨(by change _ = _;omega),H21,H22,H23,hx.1.2,hx,hp,hb.2,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8⟩
  Exists sorted keys tail left_data right_data
  entailer!

private noncomputable def canonical_solver_entail_wit_12_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ” &&
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) = ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ” &&
  “ ((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= ((n * n) * n)) ” &&
  “ ((0 : Int) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))))) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_12_1 := by
  change canonical_solver_entail_wit_12_1
  unfold canonical_solver_entail_wit_12_1
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44
  simp only[Int.sub_zero] at H1 H3
  have hu:=unique_perm values sorted keys H32 H34
  have hl:KeyAt keys (Z.quot (Znth i values 0) k) retval := ⟨⟨H8,by omega⟩,H3⟩
  have hr:KeyAt keys (Znth i values 0*k) retval_2 := ⟨⟨H5,by omega⟩,H1⟩
  have ha:=next_count_hit values keys left_data right_data k i ans ix retval retval_2 hu H40 ⟨H23,by omega⟩ (by omega) H39 H11 hl hr
  have hc:=counting_step values keys left_data right_data k i ans ix _ hu H40 ⟨H23,by omega⟩ H39 ha
  have hbl:=profile_bounds values keys _ 0 (i+1) hc.1
  have hbr:=profile_bounds values keys _ (i+1) (Zlength values) hc.2.1
  have hb:=triple_bounds k values (i+1)
  rw[←ha,←Int.mul_assoc] at hb
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = ((@Zlength Int) (keys)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    (((0 : Int) <= (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))))) ∧
    (((ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))) <= ((((@Zlength Int) (values)) * ((@Zlength Int) (values))) * ((@Zlength Int) (values))))) ∧
    ((CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (ans + ((Znth retval left_data (0 : Int)) * (Znth retval_2 ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))) ∧ True := by
    exact ⟨(by change _ = _;omega),hc.1.1,hc.2.1.1,H32,H33,H34,(by change 0≤i+1;omega),(by change i+1≤_;omega),hb.1,hb.2,hc,(by simpa only[Int.sub_zero] using hbl),hbr,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11, hPure12, hPure13⟩
  Exists sorted keys tail (replace_Znth ix (Znth ix left_data 0 + 1) left_data) (replace_Znth ix (Znth ix right_data 0 - 1) right_data)
  entailer!

private noncomputable def canonical_solver_entail_wit_12_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH3 : (retval < un)) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH10 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH11 : (a ≠ (0 : Int))) (PreH12 : (vals ≠ (0 : Int))) (PreH13 : (left ≠ (0 : Int))) (PreH14 : (right ≠ (0 : Int))) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i < n)) (PreH24 : ((0 : Int) <= ans)) (PreH25 : (ans <= ((n * n) * n))) (PreH26 : (((@Zlength Int) (sorted)) = n)) (PreH27 : (((@Zlength Int) (keys)) = un)) (PreH28 : (((@Zlength Int) (tail)) = (n - un))) (PreH29 : (((@Zlength Int) (left_data)) = un)) (PreH30 : (((@Zlength Int) (right_data)) = un)) (PreH31 : (Permutation values sorted)) (PreH32 : (increasing sorted)) (PreH33 : (UniqueKeys sorted keys)) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH36 : ((0 : Int) <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH39 : (CountingState k values i keys left_data right_data ans)) (PreH40 : (1 <= (Znth ix right_data (0 : Int)))) (PreH41 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_12_2 := by
  change canonical_solver_entail_wit_12_2
  unfold canonical_solver_entail_wit_12_2
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43
  have hu:=unique_perm values sorted keys H31 H33
  have ha:=next_count_miss_right values keys left_data right_data k i ans retval_2 hu H39 ⟨H22,by omega⟩ (by omega) H6 (Or.inl (by omega))
  have hc:=counting_step values keys left_data right_data k i ans ix ans hu H39 ⟨H22,by omega⟩ H38 ha
  have hbl:=profile_bounds values keys _ 0 (i+1) hc.1
  have hbr:=profile_bounds values keys _ (i+1) (Zlength values) hc.2.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = ((@Zlength Int) (keys)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    ((CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))) ∧ True := by
    exact ⟨(by change _ = _;omega),hc.1.1,hc.2.1.1,H31,H32,H33,(by change 0≤i+1;omega),(by change i+1≤_;omega),hc,(by simpa only[Int.sub_zero] using hbl),hbr,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11⟩
  Exists sorted keys tail (replace_Znth ix (Znth ix left_data 0 + 1) left_data) (replace_Znth ix (Znth ix right_data 0 - 1) right_data)
  entailer!

private noncomputable def canonical_solver_entail_wit_12_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= un)) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH8 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (vals ≠ (0 : Int))) (PreH11 : (left ≠ (0 : Int))) (PreH12 : (right ≠ (0 : Int))) (PreH13 : (n = ((@Zlength Int) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans <= ((n * n) * n))) (PreH24 : (((@Zlength Int) (sorted)) = n)) (PreH25 : (((@Zlength Int) (keys)) = un)) (PreH26 : (((@Zlength Int) (tail)) = (n - un))) (PreH27 : (((@Zlength Int) (left_data)) = un)) (PreH28 : (((@Zlength Int) (right_data)) = un)) (PreH29 : (Permutation values sorted)) (PreH30 : (increasing sorted)) (PreH31 : (UniqueKeys sorted keys)) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH34 : ((0 : Int) <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : (1 <= (Znth ix right_data (0 : Int)))) (PreH39 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH40 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_12_3 := by
  change canonical_solver_entail_wit_12_3
  unfold canonical_solver_entail_wit_12_3
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hu:=unique_perm values sorted keys H29 H31
  have ha:=next_count_miss_left values keys left_data right_data k i ans retval hu H37 ⟨H20,by omega⟩ (by omega) H7 (Or.inl (by omega))
  have hc:=counting_step values keys left_data right_data k i ans ix ans hu H37 ⟨H20,by omega⟩ H36 ha
  have hbl:=profile_bounds values keys _ 0 (i+1) hc.1
  have hbr:=profile_bounds values keys _ (i+1) (Zlength values) hc.2.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = ((@Zlength Int) (keys)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    ((CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))) ∧ True := by
    exact ⟨(by change _ = _;omega),hc.1.1,hc.2.1.1,H29,H30,H31,(by change 0≤i+1;omega),(by change i+1≤_;omega),hc,(by simpa only[Int.sub_zero] using hbl),hbr,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11⟩
  Exists sorted keys tail (replace_Znth ix (Znth ix left_data 0 + 1) left_data) (replace_Znth ix (Znth ix right_data 0 - 1) right_data)
  entailer!

private noncomputable def canonical_solver_entail_wit_12_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval - (0 : Int)) keys (0 : Int)) ≠ (Z.quot (Znth i values (0 : Int)) k))) (PreH2 : (retval < un)) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH6 : ((0 : Int) <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH9 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < n)) (PreH23 : ((0 : Int) <= ans)) (PreH24 : (ans <= ((n * n) * n))) (PreH25 : (((@Zlength Int) (sorted)) = n)) (PreH26 : (((@Zlength Int) (keys)) = un)) (PreH27 : (((@Zlength Int) (tail)) = (n - un))) (PreH28 : (((@Zlength Int) (left_data)) = un)) (PreH29 : (((@Zlength Int) (right_data)) = un)) (PreH30 : (Permutation values sorted)) (PreH31 : (increasing sorted)) (PreH32 : (UniqueKeys sorted keys)) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH35 : ((0 : Int) <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH38 : (CountingState k values i keys left_data right_data ans)) (PreH39 : (1 <= (Znth ix right_data (0 : Int)))) (PreH40 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_12_4 := by
  change canonical_solver_entail_wit_12_4
  unfold canonical_solver_entail_wit_12_4
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  have hu:=unique_perm values sorted keys H30 H32
  simp only[Int.sub_zero] at H1
  have ha:=next_count_miss_left values keys left_data right_data k i ans retval hu H38 ⟨H21,by omega⟩ (by omega) H8 (Or.inr H1)
  have hc:=counting_step values keys left_data right_data k i ans ix ans hu H38 ⟨H21,by omega⟩ H37 ha
  have hbl:=profile_bounds values keys _ 0 (i+1) hc.1
  have hbr:=profile_bounds values keys _ (i+1) (Zlength values) hc.2.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = ((@Zlength Int) (keys)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    ((CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))) ∧ True := by
    exact ⟨(by change _ = _;omega),hc.1.1,hc.2.1.1,H30,H31,H32,(by change 0≤i+1;omega),(by change i+1≤_;omega),hc,(by simpa only[Int.sub_zero] using hbl),hbr,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11⟩
  Exists sorted keys tail (replace_Znth ix (Znth ix left_data 0 + 1) left_data) (replace_Znth ix (Znth ix right_data 0 - 1) right_data)
  entailer!

private noncomputable def canonical_solver_entail_wit_12_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Znth (retval_2 - (0 : Int)) keys (0 : Int)) ≠ ((Znth i values (0 : Int)) * k))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - (0 : Int)) keys (0 : Int)) = (Z.quot (Znth i values (0 : Int)) k))) (PreH4 : (retval < un)) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values (0 : Int)) * k) retval_2)) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH11 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (((@Zlength Int) (sorted)) = n)) (PreH28 : (((@Zlength Int) (keys)) = un)) (PreH29 : (((@Zlength Int) (tail)) = (n - un))) (PreH30 : (((@Zlength Int) (left_data)) = un)) (PreH31 : (((@Zlength Int) (right_data)) = un)) (PreH32 : (Permutation values sorted)) (PreH33 : (increasing sorted)) (PreH34 : (UniqueKeys sorted keys)) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH37 : ((0 : Int) <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH40 : (CountingState k values i keys left_data right_data ans)) (PreH41 : (1 <= (Znth ix right_data (0 : Int)))) (PreH42 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH43 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH44 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_12_5 := by
  change canonical_solver_entail_wit_12_5
  unfold canonical_solver_entail_wit_12_5
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44
  have hu:=unique_perm values sorted keys H32 H34
  simp only[Int.sub_zero] at H1
  have ha:=next_count_miss_right values keys left_data right_data k i ans retval_2 hu H40 ⟨H23,by omega⟩ (by omega) H7 (Or.inr H1)
  have hc:=counting_step values keys left_data right_data k i ans ix ans hu H40 ⟨H23,by omega⟩ H39 ha
  have hbl:=profile_bounds values keys _ 0 (i+1) hc.1
  have hbr:=profile_bounds values keys _ (i+1) (Zlength values) hc.2.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = ((@Zlength Int) (keys)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    ((CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))) ∧ True := by
    exact ⟨(by change _ = _;omega),hc.1.1,hc.2.1.1,H32,H33,H34,(by change 0≤i+1;omega),(by change i+1≤_;omega),hc,(by simpa only[Int.sub_zero] using hbl),hbr,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11⟩
  Exists sorted keys tail (replace_Znth ix (Znth ix left_data 0 + 1) left_data) (replace_Znth ix (Znth ix right_data 0 - 1) right_data)
  entailer!

private noncomputable def canonical_solver_entail_wit_12_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full left un ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  EX sorted_2 : (List Int), EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (a ≠ (0 : Int)) ” &&
  “ (vals ≠ (0 : Int)) ” &&
  “ (left ≠ (0 : Int)) ” &&
  “ (right ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= un) ” &&
  “ (un <= n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ” &&
  “ (Permutation values sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (UniqueKeys sorted_2 keys_2) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys_2 (0 : Int))) ∧ ((Znth j keys_2 (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= ((n * n) * n)) ” &&
  “ (CountingState k values (i + 1) keys_2 left_data_2 right_data_2 ans) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data_2 (0 : Int))) ∧ ((Znth j left_data_2 (0 : Int)) <= (i + 1)))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data_2 (0 : Int))) ∧ ((Znth j right_data_2 (0 : Int)) <= (n - (i + 1))))) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys_2)
  ** (naive_C_Rules.Int64Array.seg vals un n tail_2)
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) ≠ (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1)))) ” &&
  “ (CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans) ” &&
  “ (UniqueKeys values keys) ” &&
  “ (increasing values) ” &&
  “ (Permutation values values) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = un) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = un) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_12_6 := by
  change canonical_solver_entail_wit_12_6
  unfold canonical_solver_entail_wit_12_6
  left
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hu:=unique_perm values sorted keys H22 H24
  have ha:=next_count_nondiv values keys left_data right_data k i ans H30 ⟨H13,by omega⟩ (by omega) H1
  have hc:=counting_step values keys left_data right_data k i ans ix ans hu H30 ⟨H13,by omega⟩ H29 ha
  have hbl:=profile_bounds values keys _ 0 (i+1) hc.1
  have hbr:=profile_bounds values keys _ (i+1) (Zlength values) hc.2.1
  have hPure :
    ((((@Zlength Int) (sorted)) = ((@Zlength Int) (values)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)))) = ((@Zlength Int) (keys)))) ∧
    ((((@Zlength Int) (((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))) = ((@Zlength Int) (keys)))) ∧
    ((Permutation values sorted)) ∧
    ((increasing sorted)) ∧
    ((UniqueKeys sorted keys)) ∧
    (((0 : Int) <= (i + 1))) ∧
    (((i + 1) <= ((@Zlength Int) (values)))) ∧
    ((CountingState k values (i + 1) keys ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) ans)) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix left_data (0 : Int)) + 1)) (left_data)) (0 : Int)) <= (i + 1))))) ∧
    (forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (keys)))) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)) (0 : Int)) <= (((@Zlength Int) (values)) - (i + 1)))))) ∧ True := by
    exact ⟨(by change _ = _;omega),hc.1.1,hc.2.1.1,H22,H23,H24,(by change 0≤i+1;omega),(by change i+1≤_;omega),hc,(by simpa only[Int.sub_zero] using hbl),hbr,True.intro⟩
  rcases hPure with ⟨hPure0, hPure1, hPure2, hPure3, hPure4, hPure5, hPure6, hPure7, hPure8, hPure9, hPure10, hPure11⟩
  Exists sorted keys tail (replace_Znth ix (Znth ix left_data 0 + 1) left_data) (replace_Znth ix (Znth ix right_data 0 - 1) right_data)
  entailer!

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (CountingState k values i keys left_data right_data ans)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.full right un right_data)
|--
  EX keys_2 : (List Int), EX tail_2 : (List Int), EX left_data_2 : (List Int), EX right_data_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data_2)) = un) ” &&
  “ (((@Zlength Int) (right_data_2)) = un) ”
  &&  (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full vals n (keys_2 ++ tail_2))
  ** (naive_C_Rules.Int64Array.full left un left_data_2)
  ** (naive_C_Rules.Int64Array.full right un right_data_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (CountingState k values i keys left_data right_data ans)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
|--
  EX keys_2 : (List Int), EX tail_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.Spec  k values ans) ” &&
  “ (((@Zlength Int) (keys_2)) = un) ” &&
  “ (((@Zlength Int) (tail_2)) = (n - un)) ” &&
  “ (((@Zlength Int) (left_data)) = un) ” &&
  “ (((@Zlength Int) (right_data)) = un) ”
  &&  (naive_C_Rules.Int64Array.full vals n (keys_2 ++ tail_2))
)

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  right
  intro values n k sorted keys tail left_data right_data a vals left right un i ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  have he:i=Zlength values := by omega
  rw[he] at H27
  have hp:=counting_final values keys left_data right_data k ans H27
  sep_apply (naive_C_Rules.Int64Array.seg_merge_to_full vals 0 un n keys tail ⟨by omega,by omega⟩)
  simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
  Exists keys tail
  entailer!

private noncomputable def canonical_solver_partial_solve_wit_17_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data)) (PreH26 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "index" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.full right un right_data)
|--
  “ (increasing keys) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (i <= INT_MAX)) (PreH4 : (un <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (un >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (vals ≠ (0 : Int))) (PreH12 : (left ≠ (0 : Int))) (PreH13 : (right ≠ (0 : Int))) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (((@Zlength Int) (sorted)) = n)) (PreH22 : (((@Zlength Int) (keys)) = un)) (PreH23 : (((@Zlength Int) (tail)) = (n - un))) (PreH24 : (((@Zlength Int) (left_data)) = un)) (PreH25 : (((@Zlength Int) (right_data)) = un)) (PreH26 : (Permutation values sorted)) (PreH27 : (increasing sorted)) (PreH28 : (UniqueKeys sorted keys)) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= n)) (PreH33 : (RightBuildState values i keys right_data)) (PreH34 : (left_data = ((@repeat_Z Int) ((0 : Int)) (un)))) (PreH35 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "index" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.full right un right_data)
|--
  “ (increasing keys) ”
)

theorem proof_of_solver_partial_solve_wit_17_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_partial_solve_wit_17_pure := by
  change canonical_solver_partial_solve_wit_17_pure
  unfold canonical_solver_partial_solve_wit_17_pure
  right
  intro values input n k sorted keys tail left_data right_data a vals left right un i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 state hh
  exact H28.1

private noncomputable def canonical_solver_partial_solve_wit_21_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Int) (sorted)) = n)) (PreH14 : (((@Zlength Int) (keys)) = un)) (PreH15 : (((@Zlength Int) (tail)) = (n - un))) (PreH16 : (((@Zlength Int) (left_data)) = un)) (PreH17 : (((@Zlength Int) (right_data)) = un)) (PreH18 : (Permutation values sorted)) (PreH19 : (increasing sorted)) (PreH20 : (UniqueKeys sorted keys)) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans <= ((n * n) * n))) (PreH27 : (CountingState k values i keys left_data right_data ans)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "ix" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.full right un right_data)
|--
  “ (increasing keys) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : (ans >= (-9223372036854775808))) (PreH4 : (k >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (un <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i >= INT_MIN)) (PreH9 : (un >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (a ≠ (0 : Int))) (PreH13 : (vals ≠ (0 : Int))) (PreH14 : (left ≠ (0 : Int))) (PreH15 : (right ≠ (0 : Int))) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (((@Zlength Int) (sorted)) = n)) (PreH24 : (((@Zlength Int) (keys)) = un)) (PreH25 : (((@Zlength Int) (tail)) = (n - un))) (PreH26 : (((@Zlength Int) (left_data)) = un)) (PreH27 : (((@Zlength Int) (right_data)) = un)) (PreH28 : (Permutation values sorted)) (PreH29 : (increasing sorted)) (PreH30 : (UniqueKeys sorted keys)) (PreH31 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH32 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH33 : ((0 : Int) <= i)) (PreH34 : (i <= n)) (PreH35 : ((0 : Int) <= ans)) (PreH36 : (ans <= ((n * n) * n))) (PreH37 : (CountingState k values i keys left_data right_data ans)) (PreH38 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH39 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "ix" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
  ** (naive_C_Rules.Int64Array.full right un right_data)
|--
  “ (increasing keys) ”
)

theorem proof_of_solver_partial_solve_wit_21_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_partial_solve_wit_21_pure := by
  change canonical_solver_partial_solve_wit_21_pure
  unfold canonical_solver_partial_solve_wit_21_pure
  right
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 state hh
  exact H30.1

private noncomputable def canonical_solver_partial_solve_wit_27_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (vals ≠ (0 : Int))) (PreH4 : (left ≠ (0 : Int))) (PreH5 : (right ≠ (0 : Int))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= ans)) (PreH16 : (ans <= ((n * n) * n))) (PreH17 : (((@Zlength Int) (sorted)) = n)) (PreH18 : (((@Zlength Int) (keys)) = un)) (PreH19 : (((@Zlength Int) (tail)) = (n - un))) (PreH20 : (((@Zlength Int) (left_data)) = un)) (PreH21 : (((@Zlength Int) (right_data)) = un)) (PreH22 : (Permutation values sorted)) (PreH23 : (increasing sorted)) (PreH24 : (UniqueKeys sorted keys)) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH27 : ((0 : Int) <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH30 : (CountingState k values i keys left_data right_data ans)) (PreH31 : (1 <= (Znth ix right_data (0 : Int)))) (PreH32 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH34 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "li" ) )) # Int |->_)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
|--
  “ (increasing keys) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : ((Z.quot (Znth i values (0 : Int)) k) <= 9223372036854775807)) (PreH4 : (((Znth i values (0 : Int)) * k) <= 9223372036854775807)) (PreH5 : (ans >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : ((Z.quot (Znth i values (0 : Int)) k) >= (-9223372036854775808))) (PreH8 : (((Znth i values (0 : Int)) * k) >= (-9223372036854775808))) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (ix >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (un >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH18 : (a ≠ (0 : Int))) (PreH19 : (vals ≠ (0 : Int))) (PreH20 : (left ≠ (0 : Int))) (PreH21 : (right ≠ (0 : Int))) (PreH22 : (n = ((@Zlength Int) (values)))) (PreH23 : (1 <= k)) (PreH24 : (k <= 200000)) (PreH25 : (1 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (1 <= un)) (PreH28 : (un <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i < n)) (PreH31 : ((0 : Int) <= ans)) (PreH32 : (ans <= ((n * n) * n))) (PreH33 : (((@Zlength Int) (sorted)) = n)) (PreH34 : (((@Zlength Int) (keys)) = un)) (PreH35 : (((@Zlength Int) (tail)) = (n - un))) (PreH36 : (((@Zlength Int) (left_data)) = un)) (PreH37 : (((@Zlength Int) (right_data)) = un)) (PreH38 : (Permutation values sorted)) (PreH39 : (increasing sorted)) (PreH40 : (UniqueKeys sorted keys)) (PreH41 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH42 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH43 : ((0 : Int) <= ix)) (PreH44 : (ix < un)) (PreH45 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH46 : (CountingState k values i keys left_data right_data ans)) (PreH47 : (1 <= (Znth ix right_data (0 : Int)))) (PreH48 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH49 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH50 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "li" ) )) # Int |->_)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
|--
  “ (increasing keys) ”
)

theorem proof_of_solver_partial_solve_wit_27_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_partial_solve_wit_27_pure := by
  change canonical_solver_partial_solve_wit_27_pure
  unfold canonical_solver_partial_solve_wit_27_pure
  right
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 state hh
  exact H40.1

private noncomputable def canonical_solver_partial_solve_wit_28_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH4 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH5 : (a ≠ (0 : Int))) (PreH6 : (vals ≠ (0 : Int))) (PreH7 : (left ≠ (0 : Int))) (PreH8 : (right ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= ((n * n) * n))) (PreH20 : (((@Zlength Int) (sorted)) = n)) (PreH21 : (((@Zlength Int) (keys)) = un)) (PreH22 : (((@Zlength Int) (tail)) = (n - un))) (PreH23 : (((@Zlength Int) (left_data)) = un)) (PreH24 : (((@Zlength Int) (right_data)) = un)) (PreH25 : (Permutation values sorted)) (PreH26 : (increasing sorted)) (PreH27 : (UniqueKeys sorted keys)) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH30 : ((0 : Int) <= ix)) (PreH31 : (ix < un)) (PreH32 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH33 : (CountingState k values i keys left_data right_data ans)) (PreH34 : (1 <= (Znth ix right_data (0 : Int)))) (PreH35 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH36 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH37 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "ri" ) )) # Int |->_)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
|--
  “ (increasing keys) ”
) ∨
(
forall (values : (List Int)) (input : Int) (n : Int) (k : Int) (sorted : (List Int)) (keys : (List Int)) (tail : (List Int)) (left_data : (List Int)) (right_data : (List Int)) (a : Int) (vals : Int) (left : Int) (right : Int) (un : Int) (i : Int) (ans : Int) (ix : Int) (retval : Int) ,
forall (PreH1 : (ans <= 9223372036854775807)) (PreH2 : (k <= 9223372036854775807)) (PreH3 : ((Z.quot (Znth i values (0 : Int)) k) <= 9223372036854775807)) (PreH4 : (((Znth i values (0 : Int)) * k) <= 9223372036854775807)) (PreH5 : (ans >= (-9223372036854775808))) (PreH6 : (k >= (-9223372036854775808))) (PreH7 : ((Z.quot (Znth i values (0 : Int)) k) >= (-9223372036854775808))) (PreH8 : (((Znth i values (0 : Int)) * k) >= (-9223372036854775808))) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (retval <= INT_MAX)) (PreH14 : (ix >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (un >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : ((0 : Int) <= retval)) (PreH20 : (retval <= un)) (PreH21 : (LowerBoundResult keys (Z.quot (Znth i values (0 : Int)) k) retval)) (PreH22 : ((Z.rem (Znth i values (0 : Int)) k) = (0 : Int))) (PreH23 : (a ≠ (0 : Int))) (PreH24 : (vals ≠ (0 : Int))) (PreH25 : (left ≠ (0 : Int))) (PreH26 : (right ≠ (0 : Int))) (PreH27 : (n = ((@Zlength Int) (values)))) (PreH28 : (1 <= k)) (PreH29 : (k <= 200000)) (PreH30 : (1 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (1 <= un)) (PreH33 : (un <= n)) (PreH34 : ((0 : Int) <= i)) (PreH35 : (i < n)) (PreH36 : ((0 : Int) <= ans)) (PreH37 : (ans <= ((n * n) * n))) (PreH38 : (((@Zlength Int) (sorted)) = n)) (PreH39 : (((@Zlength Int) (keys)) = un)) (PreH40 : (((@Zlength Int) (tail)) = (n - un))) (PreH41 : (((@Zlength Int) (left_data)) = un)) (PreH42 : (((@Zlength Int) (right_data)) = un)) (PreH43 : (Permutation values sorted)) (PreH44 : (increasing sorted)) (PreH45 : (UniqueKeys sorted keys)) (PreH46 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((-1000000000) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000)))) (PreH47 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((-1000000000) <= (Znth j keys (0 : Int))) ∧ ((Znth j keys (0 : Int)) <= 1000000000)))) (PreH48 : ((0 : Int) <= ix)) (PreH49 : (ix < un)) (PreH50 : (KeyAt keys (Znth i values (0 : Int)) ix)) (PreH51 : (CountingState k values i keys left_data right_data ans)) (PreH52 : (1 <= (Znth ix right_data (0 : Int)))) (PreH53 : ((Znth ix right_data (0 : Int)) <= (n - i))) (PreH54 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j left_data (0 : Int))) ∧ ((Znth j left_data (0 : Int)) <= i)))) (PreH55 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < un)) -> (((0 : Int) <= (Znth j right_data (0 : Int))) ∧ ((Znth j right_data (0 : Int)) <= (n - i))))) ,
  ((( &( "ri" ) )) # Int |->_)
  ** (naive_C_Rules.Int64Array.seg vals (0 : Int) un keys)
  ** ((( &( "li" ) )) # Int |-> (retval))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth i values (0 : Int)) * k)))
  ** ((( &( "lo" ) )) # Int64 |-> ((Z.quot (Znth i values (0 : Int)) k)))
  ** (naive_C_Rules.Int64Array.full right un ((@replace_Znth Int) (ix) (((Znth ix right_data (0 : Int)) - 1)) (right_data)))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "un" ) )) # Int |-> (un))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int64 |-> (ans))
  ** ((( &( "ix" ) )) # Int |-> (ix))
  ** (naive_C_Rules.Int64Array.full input n values)
  ** (naive_C_Rules.Int64Array.seg vals un n tail)
  ** (naive_C_Rules.Int64Array.full left un left_data)
|--
  “ (increasing keys) ”
)

theorem proof_of_solver_partial_solve_wit_28_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_partial_solve_wit_28_pure := by
  change canonical_solver_partial_solve_wit_28_pure
  unfold canonical_solver_partial_solve_wit_28_pure
  right
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 state hh
  exact H45.1

theorem proof_of_solver_safety_wit_38 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_safety_wit_38 := by
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  have hcount := PreH40 ix (by omega)
  split_pures <;> dump_pre_spatial <;> omega

theorem proof_of_solver_safety_wit_40 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_safety_wit_40 := by
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  have hcount := PreH41 ix (by omega)
  split_pures <;> dump_pre_spatial <;> omega

theorem proof_of_solver_safety_wit_42 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_safety_wit_42 := by
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44
  have hcount := PreH43 ix (by omega)
  split_pures <;> dump_pre_spatial <;> omega

theorem proof_of_solver_safety_wit_44 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_goal.solver_safety_wit_44 := by
  intro values input n k sorted keys tail left_data right_data a vals left right un i ans ix PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  have hcount := PreH33 ix (by omega)
  split_pures <;> dump_pre_spatial <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_proof_manual
