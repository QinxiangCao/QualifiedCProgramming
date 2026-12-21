import SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_paint_house_ii_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  (naive_C_Rules.IntPtrArray2.full costs n costs_l)
|--
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k (0 : Int) (0 : Int) (0 : Int) (-1)) ”
  &&  (naive_C_Rules.IntPtrArray2.full costs n costs_l)
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  TT && emp 
|--
  “ (PaintHouseIIRowMinima costs_l n k (0 : Int) (0 : Int) (0 : Int) (-1)) ”
  &&  emp
)

theorem proof_of_paint_house_ii_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_1 := by
  change canonical_paint_house_ii_entail_wit_1
  unfold canonical_paint_house_ii_entail_wit_1
  right
  intro costs_l n k H1 H2 H3 H4 H5 H6 H7 H8 H9 state hh
  have hp:PaintHouseIIRowMinima costs_l n k 0 0 0 (-1) := Or.inl ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_paint_house_ii_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  (naive_C_Rules.IntPtrArray2.full costs n costs_l)
|--
  EX row_ptr : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((-1) <= min1_color) ” &&
  “ (min1_color < k) ” &&
  “ ((0 : Int) <= min1) ” &&
  “ (min1 <= 1000000000) ” &&
  “ ((0 : Int) <= min2) ” &&
  “ (min2 <= 1000000000) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < k) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (1000000000 <= 1000000000) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (1000000000 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (0 : Int) min1 min2 min1_color 1000000000 1000000000 (-1)) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (0 : Int) min1 min2 min1_color 1000000000 1000000000 (-1)) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ”
  &&  emp
)

theorem proof_of_paint_house_ii_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_2 := by
  change canonical_paint_house_ii_entail_wit_2
  unfold canonical_paint_house_ii_entail_wit_2
  right
  intro costs_l n k i min1_color min1 min2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hl:=row_length costs_l k i __default H8 ⟨H11,by omega⟩
  have hp:PaintHouseIIColorMinima costs_l n k i 0 min1 min2 min1_color 1000000000 1000000000 (-1) := ⟨H21,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨hp,hl,hh.2⟩

private noncomputable def canonical_paint_house_ii_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= min2) ” &&
  “ (min2 <= 1000000000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((min2 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIPrevSelection min1 min2 c c min2) ” &&
  “ ((min2 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ”
  &&  emp
)

theorem proof_of_paint_house_ii_entail_wit_3_1 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_3_1 := by
  change canonical_paint_house_ii_entail_wit_3_1
  unfold canonical_paint_house_ii_entail_wit_3_1
  right
  intro costs_l n k i c min1_color min1 min2 new_min1_color new_min1 new_min2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 state hh
  have hb:=cost_bounds costs_l n k H8 H9 H10 H11
  have he:Znth i costs_l __default=Znth i costs_l [] := Znth_indep costs_l i __default [] ⟨H13,by omega⟩
  have hread:Znth c (Znth i costs_l __default) 0=PaintCostAt costs_l i c := by rw[he];rfl
  have hs:PaintHouseIIPrevSelection min1 min2 min1_color c min2 := by unfold PaintHouseIIPrevSelection;rw[if_pos H1]
  have hp:=next_candidate costs_l n k i min1 min2 min1_color c min2 ⟨H13,H14⟩ ⟨H15,H2⟩ H31 hs
  have hv:=prefix_bounds costs_l n k (i+1) c _ hb hp
  have hu:min2+Znth c (Znth i costs_l __default) 0≤1000000000 := by rw[hread];omega
  have hc:=hb i c ⟨H13,H14⟩ ⟨H15,H2⟩
  rw[←hread] at hc
  rw[←H1] at hs
  exact ⟨hs,hu,hc.2,hc.1,hh.2⟩

private noncomputable def canonical_paint_house_ii_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c ≠ min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= min1) ” &&
  “ (min1 <= 1000000000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((min1 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c ≠ min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min1) ” &&
  “ ((min1 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ”
  &&  emp
)

theorem proof_of_paint_house_ii_entail_wit_3_2 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_3_2 := by
  change canonical_paint_house_ii_entail_wit_3_2
  unfold canonical_paint_house_ii_entail_wit_3_2
  right
  intro costs_l n k i c min1_color min1 min2 new_min1_color new_min1 new_min2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 state hh
  have hb:=cost_bounds costs_l n k H8 H9 H10 H11
  have he:Znth i costs_l __default=Znth i costs_l [] := Znth_indep costs_l i __default [] ⟨H13,by omega⟩
  have hread:Znth c (Znth i costs_l __default) 0=PaintCostAt costs_l i c := by rw[he];rfl
  have hs:PaintHouseIIPrevSelection min1 min2 min1_color c min1 := by unfold PaintHouseIIPrevSelection;rw[if_neg H1]
  have hp:=next_candidate costs_l n k i min1 min2 min1_color c min1 ⟨H13,H14⟩ ⟨H15,H2⟩ H31 hs
  have hv:=prefix_bounds costs_l n k (i+1) c _ hb hp
  have hu:min1+Znth c (Znth i costs_l __default) 0≤1000000000 := by rw[hread];omega
  have hc:=hb i c ⟨H13,H14⟩ ⟨H15,H2⟩
  rw[←hread] at hc
  exact ⟨hs,hu,hc.2,hc.1,hh.2⟩

private noncomputable def canonical_paint_house_ii_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c < k)) (PreH16 : ((0 : Int) <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH19 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < n)) (PreH27 : ((0 : Int) <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) = (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev) ” &&
  “ ((-1) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1 c) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c < k)) (PreH16 : ((0 : Int) <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH19 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < n)) (PreH27 : ((0 : Int) <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1 c) ” &&
  “ (new_min1 <= 1000000000) ”
  &&  emp
)

theorem proof_of_paint_house_ii_entail_wit_4_1 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_4_1 := by
  change canonical_paint_house_ii_entail_wit_4_1
  unfold canonical_paint_house_ii_entail_wit_4_1
  right
  intro costs_l n k i c prev min1_color min2 min1 new_min1_color new_min2 new_min1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 state hh
  have hb:=cost_bounds costs_l n k H7 H8 H9 H10
  have he:Znth i costs_l __default=Znth i costs_l [] := Znth_indep costs_l i __default [] ⟨H12,by omega⟩
  have hread:Znth c (Znth i costs_l __default) 0=PaintCostAt costs_l i c := by rw[he];rfl
  have hv:=color_minima_bounds costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color hb H3 (by omega) (by omega) H29
  have hp:=color_update_best costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color prev (prev+Znth c (Znth i costs_l __default) 0) ⟨H12,H13⟩ ⟨H14,H15⟩ H1 H21 (by rw[hread]) H29
  exact ⟨hp,hv.1.2,hh.2⟩

private noncomputable def canonical_paint_house_ii_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) = (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev) ” &&
  “ ((-1) <= new_min1_color) ” &&
  “ (new_min1_color < k) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1_color) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1_color) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1_color < k) ” &&
  “ ((-1) <= new_min1_color) ”
  &&  emp
)

theorem proof_of_paint_house_ii_entail_wit_4_2 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_4_2 := by
  change canonical_paint_house_ii_entail_wit_4_2
  unfold canonical_paint_house_ii_entail_wit_4_2
  right
  intro costs_l n k i c prev min1_color min2 min1 new_min1_color new_min2 new_min1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 state hh
  have hb:=cost_bounds costs_l n k H8 H9 H10 H11
  have he:Znth i costs_l __default=Znth i costs_l [] := Znth_indep costs_l i __default [] ⟨H13,by omega⟩
  have hread:Znth c (Znth i costs_l __default) 0=PaintCostAt costs_l i c := by rw[he];rfl
  have hv:=color_minima_bounds costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color hb H4 (by omega) (by omega) H30
  have hp:=color_update_second costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color prev (prev+Znth c (Znth i costs_l __default) 0) ⟨H13,H14⟩ ⟨H15,H16⟩ H2 H1 H22 (by rw[hread]) H30
  exact ⟨hp,hv.1.1,hv.2.2.2,hv.2.2.1,hh.2⟩

private noncomputable def canonical_paint_house_ii_entail_wit_4_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) = (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev) ” &&
  “ ((-1) <= new_min1_color) ” &&
  “ (new_min1_color < k) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= new_min2) ” &&
  “ (new_min2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color) ” &&
  “ ((0 : Int) <= new_min2) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1_color < k) ” &&
  “ ((-1) <= new_min1_color) ”
  &&  emp
)

theorem proof_of_paint_house_ii_entail_wit_4_3 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_4_3 := by
  change canonical_paint_house_ii_entail_wit_4_3
  unfold canonical_paint_house_ii_entail_wit_4_3
  right
  intro costs_l n k i c prev min1_color min2 min1 new_min1_color new_min2 new_min1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 state hh
  have hb:=cost_bounds costs_l n k H8 H9 H10 H11
  have he:Znth i costs_l __default=Znth i costs_l [] := Znth_indep costs_l i __default [] ⟨H13,by omega⟩
  have hread:Znth c (Znth i costs_l __default) 0=PaintCostAt costs_l i c := by rw[he];rfl
  have hv:=color_minima_bounds costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color hb H4 (by omega) (by omega) H30
  have hnext:=next_candidate costs_l n k i min1 min2 min1_color c prev ⟨H13,H14⟩ ⟨H15,H16⟩ H25 H22
  have hvnext:=prefix_bounds costs_l n k (i+1) c _ hb hnext
  have hcap:prev+Znth c (Znth i costs_l __default) 0<PaintHouseIIInf := by rw[hread];dsimp only[PaintHouseIIInf];omega
  have hp:=color_keep costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color prev (prev+Znth c (Znth i costs_l __default) 0) ⟨H13,H14⟩ ⟨H15,H16⟩ H2 H1 hcap H22 (by rw[hread]) H30
  exact ⟨hp,hv.2.1.1,hv.1.1,hv.2.2.2,hv.2.2.1,hh.2⟩

private noncomputable def canonical_paint_house_ii_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ ((-1) <= min1_color) ” &&
  “ (min1_color < k) ” &&
  “ ((0 : Int) <= min1) ” &&
  “ (min1 <= 1000000000) ” &&
  “ ((0 : Int) <= min2) ” &&
  “ (min2 <= 1000000000) ” &&
  “ ((-1) <= new_min1_color) ” &&
  “ (new_min1_color < k) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= new_min2) ” &&
  “ (new_min2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.IntArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (min2 <= 1000000000) ” &&
  “ ((0 : Int) <= min2) ” &&
  “ (min1 <= 1000000000) ” &&
  “ ((0 : Int) <= min1) ” &&
  “ (min1_color < k) ” &&
  “ ((-1) <= min1_color) ”
  &&  emp
)

theorem proof_of_paint_house_ii_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_5 := by
  change canonical_paint_house_ii_entail_wit_5
  unfold canonical_paint_house_ii_entail_wit_5
  right
  intro costs_l n k i c prev total min1_color min2 min1 new_min1_color new_min1 new_min2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 state hh
  have hb:=cost_bounds costs_l n k H6 H7 H8 H9
  have hv:=row_minima_bounds costs_l n k i min1 min2 min1_color hb (by omega) H29
  have h1:min1≤1000000000 := by omega
  have h2:min2≤1000000000 := by omega
  exact ⟨h2,hv.2.1.1,h1,hv.1.1,hv.2.2.2,hv.2.2.1,hh.2⟩

private noncomputable def canonical_paint_house_ii_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : ((0 : Int) <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : ((0 : Int) <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : ((0 : Int) <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : ((0 : Int) <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : ((0 : Int) <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-1) <= new_min1_color) ” &&
  “ (new_min1_color < k) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= new_min2) ” &&
  “ (new_min2 <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k (i + 1) new_min1 new_min2 new_min1_color) ”
  &&  (naive_C_Rules.IntPtrArray2.full costs n costs_l)
) ∨
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : ((0 : Int) <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : ((0 : Int) <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : ((0 : Int) <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : ((0 : Int) <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : ((0 : Int) <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (naive_C_Rules.IntPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ (PaintHouseIIRowMinima costs_l n k (i + 1) new_min1 new_min2 new_min1_color) ”
  &&  (naive_C_Rules.IntPtrArray2.full costs n costs_l)
)

theorem proof_of_paint_house_ii_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_entail_wit_6 := by
  change canonical_paint_house_ii_entail_wit_6
  unfold canonical_paint_house_ii_entail_wit_6
  right
  intro costs_l costs n k row_ptr i c min1_color min1 min2 new_min1_color new_min1 new_min2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  have he:c=k := by omega
  have hp:PaintHouseIIRowMinima costs_l n k (i+1) new_min1 new_min2 new_min1_color := (completed_row costs_l n k i min1 min2 min1_color new_min1 new_min2 new_min1_color H12 H4 (he ▸ H35)).2
  have hf:=naive_C_Rules.IntPtrArray2.missing_i_merge_to_full costs i n row_ptr costs_l (Znth i costs_l __default) ⟨H12,H13⟩
  rw[replace_Znth_Znth i costs_l __default] at hf
  sep_apply hf
  entailer!

private noncomputable def canonical_paint_house_ii_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  (naive_C_Rules.IntPtrArray2.full costs n costs_l)
|--
  “ (PaintHouseIIOptimalCost costs_l n k min1) ”
  &&  (naive_C_Rules.IntPtrArray2.full costs n costs_l)
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIOptimalCost costs_l n k min1) ”
  &&  emp
)

theorem proof_of_paint_house_ii_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal.paint_house_ii_return_wit_1 := by
  change canonical_paint_house_ii_return_wit_1
  unfold canonical_paint_house_ii_return_wit_1
  right
  intro costs_l n k i min1_color min1 min2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have he:i=n := by omega
  have hp:=row_answer costs_l n k min1 min2 min1_color H2 (he ▸ H21)
  exact ⟨hp,hh.2⟩

end SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_proof_manual
