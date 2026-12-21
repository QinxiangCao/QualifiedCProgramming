import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1)) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_safety_wit_7 := by
  change canonical_solver_safety_wit_7
  unfold canonical_solver_safety_wit_7
  right
  intro ls rs q l r out fvs pres i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro state hh
  have hb:=H13.2.2.2.2.2.1 (Z.quot i 3) ⟨H1,H2⟩
  constructor <;> change _≤_ <;> simp only[Int.sub_zero] <;> simp only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int)))) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_safety_wit_11 := by
  change canonical_solver_safety_wit_11
  unfold canonical_solver_safety_wit_11
  right
  intro ls rs q l r out fvs pres i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro state hh
  have hb:=H13.2.2.2.2.2.1 (Z.quot i 3) ⟨H1,H2⟩
  have hp:=H13.2.2.2.2.2.2.1 (i-1) (by omega)
  have hl:=H13.1
  have he:Znth i (fvs++[Znth (Z.quot i 3) fvs 0+1]) 0=Znth (Z.quot i 3) fvs 0+1 := by rw[←hl];exact Wood.append_last _ _ _
  constructor <;> change _≤_ <;> simp only[Int.sub_zero,he] <;> omega

private noncomputable def canonical_solver_safety_wit_19 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i outs)
  ** (naive_C_Rules.Int64Array.undef_seg out i q)
|--
  “ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))))) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i outs)
  ** (naive_C_Rules.Int64Array.undef_seg out i q)
|--
  “ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))))) ”
)

theorem proof_of_solver_safety_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_safety_wit_19 := by
  change canonical_solver_safety_wit_19
  unfold canonical_solver_safety_wit_19
  right
  intro ls rs q l r out fvs pres outs i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hquery:=H6 i ⟨H7,H1⟩
  have hf:=H9.2.2.2.2.2.1 (Znth i ls 0) (by omega)
  have hl:=H9.2.2.2.2.2.2.1 (Znth i ls 0) (by omega)
  have hr:=H9.2.2.2.2.2.2.1 (Znth i rs 0) (by omega)
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_safety_wit_20 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i outs)
  ** (naive_C_Rules.Int64Array.undef_seg out i q)
|--
  “ (((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i outs)
  ** (naive_C_Rules.Int64Array.undef_seg out i q)
|--
  “ (((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_20 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_safety_wit_20 := by
  change canonical_solver_safety_wit_20
  unfold canonical_solver_safety_wit_20
  right
  intro ls rs q l r out fvs pres outs i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hquery:=H6 i ⟨H7,H1⟩
  have hf:=H9.2.2.2.2.2.1 (Znth i ls 0) (by omega)
  have hl:=H9.2.2.2.2.2.2.1 (Znth i ls 0) (by omega)
  have hr:=H9.2.2.2.2.2.2.1 (Znth i rs 0) (by omega)
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_safety_wit_21 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i outs)
  ** (naive_C_Rules.Int64Array.undef_seg out i q)
  ** (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int)))) ”
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i outs)
  ** (naive_C_Rules.Int64Array.undef_seg out i q)
  ** (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  “ ((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_21 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_safety_wit_21 := by
  change canonical_solver_safety_wit_21
  unfold canonical_solver_safety_wit_21
  right
  intro ls rs q l r out fvs pres outs i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hquery:=H6 i ⟨H7,H1⟩
  have hf:=H9.2.2.2.2.2.1 (Znth i ls 0) (by omega)
  have hl:=H9.2.2.2.2.2.2.1 (Znth i ls 0) (by omega)
  have hr:=H9.2.2.2.2.2.2.1 (Znth i rs 0) (by omega)
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) ,
forall (PreH1 : (1 <= q)) (PreH2 : (q <= 10000)) (PreH3 : (((@Zlength Int) (ls)) = q)) (PreH4 : (((@Zlength Int) (rs)) = q)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  (((( &( "pre" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) 1 200005)
  ** (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
|--
  EX fvs : (List Int), EX pres : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres 1) ”
  &&  (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) 1 fvs)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) 1 200005)
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) 1 pres)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) 1 200005)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : ((0 : Int) <= INT_MAX)) (PreH4 : ((0 : Int) >= INT_MIN)) (PreH5 : (1 <= q)) (PreH6 : (q <= 10000)) (PreH7 : (((@Zlength Int) (ls)) = q)) (PreH8 : (((@Zlength Int) (rs)) = q)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((1 <= (Znth i ls (0 : Int))) ∧ ((Znth i ls (0 : Int)) < (Znth i rs (0 : Int)))) ∧ ((Znth i rs (0 : Int)) <= 200000)))) ,
  (((( &( "pre" ) ) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (((( &( "fv" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
|--
  EX fvs : (List Int), EX pres : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres 1) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) 1 fvs)
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) 1 pres)
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro ls rs q H1 H2 H3 H4 H5 H6 H7 H8 H9
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  refine ⟨[0],[0],H5,H6,H7,H8,H9,?_,?_,tables_initial,?_⟩
  · exact le_refl (1:Nat)
  · change (1:Nat)≤200005;omega
  · have hc:=naive_C_Rules.toContext.derivable1_sepcon_comm _ _ state hh
    exact (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _
      (naive_C_Rules.IntArray.seg_single (&("fv")) 0 0)
      (naive_C_Rules.Int64Array.seg_single (&("pre")) 0 0)) state hc

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i < 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  “ ((0 : Int) <= (Z.quot i 3)) ” &&
  “ ((Z.quot i 3) < i) ” &&
  “ (q <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (i < 200005) ” &&
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= 200005) ” &&
  “ (TripleTablesPrefix fvs pres i) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) i 200005)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  TT && emp 
|--
  “ ((Z.quot i 3) < i) ” &&
  “ ((0 : Int) <= (Z.quot i 3)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro ls rs q fvs pres i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro state hh
  have hq:Z.quot i 3=i/3 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  refine ⟨?_,?_,hh.2⟩
  · change Z.quot i 3<i;rw[hq];omega
  · change 0≤Z.quot i 3;rw[hq];omega

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) (i + 1) (pres ++ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) (i + 1) 200005)
  ** (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
|--
  EX fvs_2 : (List Int), EX pres_2 : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= 200005) ” &&
  “ (TripleTablesPrefix fvs_2 pres_2 (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) (i + 1) fvs_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) (i + 1) 200005)
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) (i + 1) pres_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) (i + 1) 200005)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.quot i 3))) (PreH2 : ((Z.quot i 3) < i)) (PreH3 : (q <= INT_MAX)) (PreH4 : (q >= INT_MIN)) (PreH5 : (i < 200005)) (PreH6 : (1 <= q)) (PreH7 : (q <= 10000)) (PreH8 : (((@Zlength Int) (ls)) = q)) (PreH9 : (((@Zlength Int) (rs)) = q)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= 200005)) (PreH13 : (TripleTablesPrefix fvs pres i)) ,
  TT && emp 
|--
  “ (TripleTablesPrefix (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (pres ++ (((Znth ((i - 1) - (0 : Int)) pres (0 : Int)) + (Znth (i - (0 : Int)) (fvs ++ (((Znth ((Z.quot i 3) - (0 : Int)) fvs (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro ls rs q fvs pres i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro state hh
  have hq:Z.quot i 3=i/3 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hl:=H13.1
  have he:Znth i (fvs++[Znth (i/3) fvs 0+1]) 0=Znth (i/3) fvs 0+1 := by rw[←hl];exact Wood.append_last _ _ _
  refine ⟨?_,hh.2⟩
  change TripleTablesPrefix _ _ (i+1)
  simp only[Int.sub_zero,hq,he]
  exact tables_snoc fvs pres i H13 H5

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.undef_full out q)
  ** (naive_C_Rules.IntArray.seg ( &( "fv" ) ) (0 : Int) i fvs)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "fv" ) ) i 200005)
  ** (naive_C_Rules.Int64Array.seg ( &( "pre" ) ) (0 : Int) i pres)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pre" ) ) i 200005)
|--
  EX fvs_2 : (List Int), EX pres_2 : (List Int), EX outs : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (TripleTablesPrefix fvs_2 pres_2 200005) ” &&
  “ (TripleTablesBridge fvs_2 pres_2) ” &&
  “ (TripleClosedFormBridge fvs_2 pres_2) ” &&
  “ (TripleOutputsPrefix ls rs outs (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (0 : Int) outs)
  ** (naive_C_Rules.Int64Array.undef_seg out (0 : Int) q)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs_2)
  ** (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres_2)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 200005)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= 200005)) (PreH9 : (TripleTablesPrefix fvs pres i)) ,
  TT && emp 
|--
  “ (TripleOutputsPrefix ls rs (@List.nil Int) (0 : Int)) ” &&
  “ (TripleClosedFormBridge fvs pres) ” &&
  “ (TripleTablesBridge fvs pres) ” &&
  “ (TripleTablesPrefix fvs pres 200005) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro ls rs q fvs pres i H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro state hh
  have hi:i=200005 := by omega
  rw[hi] at H9
  have hb:=tables_full fvs pres H9
  exact ⟨outputs_initial ls rs,tables_closed_form fvs pres hb,hb,H9,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) (outs ++ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) q)
  ** (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres)
  ** (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs)
|--
  EX fvs_2 : (List Int), EX pres_2 : (List Int), EX outs_2 : (List Int),
  “ (1 <= q) ” &&
  “ (q <= 10000) ” &&
  “ (((@Zlength Int) (ls)) = q) ” &&
  “ (((@Zlength Int) (rs)) = q) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ (TripleTablesPrefix fvs_2 pres_2 200005) ” &&
  “ (TripleTablesBridge fvs_2 pres_2) ” &&
  “ (TripleClosedFormBridge fvs_2 pres_2) ” &&
  “ (TripleOutputsPrefix ls rs outs_2 (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) outs_2)
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) q)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs_2)
  ** (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres_2)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  TT && emp 
|--
  “ (TripleOutputsPrefix ls rs (outs ++ (((2 * (Znth (Znth i ls (0 : Int)) fvs (0 : Int))) + ((Znth (Znth i rs (0 : Int)) pres (0 : Int)) - (Znth (Znth i ls (0 : Int)) pres (0 : Int)))) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro ls rs q fvs pres outs i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hquery:=H6 i ⟨H7,H1⟩
  have hs:=H11 (Znth i ls 0) (Znth i rs 0) ⟨hquery.1.1,hquery.1.2,hquery.2⟩
  exact ⟨outputs_snoc ls rs outs i _ H12 hs,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (l : Int) (r : Int) (out : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i outs)
  ** (naive_C_Rules.Int64Array.undef_seg out i q)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs)
  ** (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres)
|--
  EX outs_2 : (List Int), EX fvs_2 : (List Int), EX pres_2 : (List Int),
  “ (((@Zlength Int) (outs_2)) = q) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < q)) -> ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib.Spec  (Znth i_2 ls (0 : Int)) (Znth i_2 rs (0 : Int)) (Znth i_2 outs_2 (0 : Int)))) ” &&
  “ (TripleTablesBridge fvs_2 pres_2) ”
  &&  (naive_C_Rules.IntArray.full l q ls)
  ** (naive_C_Rules.IntArray.full r q rs)
  ** (naive_C_Rules.Int64Array.full out q outs_2)
  ** (naive_C_Rules.IntArray.full ( &( "fv" ) ) 200005 fvs_2)
  ** (naive_C_Rules.Int64Array.full ( &( "pre" ) ) 200005 pres_2)
) ∨
(
forall (ls : (List Int)) (rs : (List Int)) (q : Int) (fvs : (List Int)) (pres : (List Int)) (outs : (List Int)) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= q)) (PreH3 : (q <= 10000)) (PreH4 : (((@Zlength Int) (ls)) = q)) (PreH5 : (((@Zlength Int) (rs)) = q)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> (((1 <= (Znth k ls (0 : Int))) ∧ ((Znth k ls (0 : Int)) < (Znth k rs (0 : Int)))) ∧ ((Znth k rs (0 : Int)) <= 200000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= q)) (PreH9 : (TripleTablesPrefix fvs pres 200005)) (PreH10 : (TripleTablesBridge fvs pres)) (PreH11 : (TripleClosedFormBridge fvs pres)) (PreH12 : (TripleOutputsPrefix ls rs outs i)) ,
  TT && emp 
|--
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < q)) -> ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib.Spec  (Znth i_2 ls (0 : Int)) (Znth i_2 rs (0 : Int)) (Znth i_2 outs (0 : Int)))) ” &&
  “ (((@Zlength Int) (outs)) = q) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro ls rs q fvs pres outs i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  have hi:i=q := by omega
  rw[hi] at H12
  exact ⟨H12.2,H12.1,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_proof_manual
