import SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_lengthOfLNDS_safety_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”
) ∨
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”
)

theorem proof_of_lengthOfLNDS_safety_wit_8 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_safety_wit_8 := by
  change canonical_lengthOfLNDS_safety_wit_8
  unfold canonical_lengthOfLNDS_safety_wit_8
  right
  intro l nums numsSize tails_cur i len x left right H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hm:=midpoint_bounds left right H1
  intro state hh
  constructor <;> change _ ≤ _ <;> simp only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_lengthOfLNDS_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) ,
  (naive_C_Rules.IntArray.undef_full ( &( "tails" ) ) 100000)
  ** (naive_C_Rules.IntArray.full nums numsSize l)
|--
  EX initialized : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (((@Zlength Int) (initialized)) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "tails" ) ) (0 : Int) (0 : Int) initialized)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) (0 : Int) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_1 := by
  change canonical_lengthOfLNDS_entail_wit_1
  unfold canonical_lengthOfLNDS_entail_wit_1
  right
  intro l numsSize H1 H2 H3 state hh
  exact ⟨rfl,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (naive_C_Rules.IntArray.seg ( &( "tails" ) ) (0 : Int) (fill + 1) (initialized ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) (fill + 1) 100000)
  ** (naive_C_Rules.IntArray.full nums numsSize l)
|--
  EX initialized_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= (fill + 1)) ” &&
  “ ((fill + 1) <= numsSize) ” &&
  “ (((@Zlength Int) (initialized_2)) = (fill + 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "tails" ) ) (0 : Int) (fill + 1) initialized_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) (fill + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((initialized ++ ((0 : Int) :: (@List.nil Int))))) = (fill + 1)) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_2 := by
  change canonical_lengthOfLNDS_entail_wit_2
  unfold canonical_lengthOfLNDS_entail_wit_2
  right
  intro l numsSize initialized fill H1 H2 H3 H4 H5 H6 H7 state hh
  exact ⟨by rw[snoc_length,H7];exact rfl,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "tails" ) ) (0 : Int) fill initialized)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) fill 100000)
|--
  EX tails_cur : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((0 : Int)) (tails_cur)) (0 : Int)) ” &&
  “ (LNDTailsRealizability l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tails_cur)) (0 : Int)) ” &&
  “ (LNDSOptimalLength l (0 : Int) (0 : Int)) ” &&
  “ (LNDTailsMinimality l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tails_cur)) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  TT && emp 
|--
  “ (LNDTailsMinimality l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int)) ” &&
  “ (LNDSOptimalLength l (0 : Int) (0 : Int)) ” &&
  “ (LNDTailsRealizability l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int)) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int)) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_3 := by
  change canonical_lengthOfLNDS_entail_wit_3
  unfold canonical_lengthOfLNDS_entail_wit_3
  right
  intro l numsSize initialized fill H1 H2 H3 H4 H5 H6 H7 state hh
  have hp:=initial_facts l initialized
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ ((Znth i l (0 : Int)) = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len (Znth i l (0 : Int)) (0 : Int) len) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len (Znth i l (0 : Int)) (0 : Int) len) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_4 := by
  change canonical_lengthOfLNDS_entail_wit_4
  unfold canonical_lengthOfLNDS_entail_wit_4
  right
  intro l numsSize tails_cur i len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hl:Zlength (sublist 0 len tails_cur)=len := by have hh:=slice_length tails_cur 0 len ⟨by omega,H8⟩ (by omega);omega
  exact ⟨partition_initial _ len (Znth i l 0) hl,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right <= len) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) < right) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len x left right) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  TT && emp 
|--
  “ ((left + (Z.quot (right - left) 2)) < right) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_5 := by
  change canonical_lengthOfLNDS_entail_wit_5
  unfold canonical_lengthOfLNDS_entail_wit_5
  right
  intro l numsSize tails_cur i len x left right H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have hm:=midpoint_bounds left right H1
  exact ⟨hm.2,hm.1,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_6_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) <= x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= (mid + 1)) ” &&
  “ ((mid + 1) <= right) ” &&
  “ (right <= len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len x (mid + 1) right) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) <= x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x (mid + 1) right) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_6_1 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_6_1 := by
  change canonical_lengthOfLNDS_entail_wit_6_1
  unfold canonical_lengthOfLNDS_entail_wit_6_1
  right
  intro l numsSize tails_cur i len x left right mid H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hl:Zlength (sublist 0 len tails_cur)=len := by have hh:=slice_length tails_cur 0 len ⟨by omega,H8⟩ (by omega);omega
  have hx:Znth mid (sublist 0 len tails_cur) 0≤x := by rw[prefix_read tails_cur len mid (by omega)];exact H1
  exact ⟨partition_left _ len x left right mid hl (by omega) H16 H20 hx,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_6_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) > x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= mid) ” &&
  “ (mid <= len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len x left mid) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) > x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left mid) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_6_2 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_6_2 := by
  change canonical_lengthOfLNDS_entail_wit_6_2
  unfold canonical_lengthOfLNDS_entail_wit_6_2
  right
  intro l numsSize tails_cur i len x left right mid H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 state hh
  have hl:Zlength (sublist 0 len tails_cur)=len := by have hh:=slice_length tails_cur 0 len ⟨by omega,H8⟩ (by omega);omega
  have hx:x<Znth mid (sublist 0 len tails_cur) 0 := by rw[prefix_read tails_cur len mid (by omega)];exact H1
  exact ⟨partition_right _ len x left right mid hl (by omega) H16 H20 hx,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize ((@replace_Znth Int) (left) (x) (tails_cur)))
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_old : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_old)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= len) ” &&
  “ (right = left) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize (((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (l)) len x left left) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (l)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (l)) len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (l)) len) ” &&
  “ (((@replace_Znth Int) (left) (x) (tails_cur)) = (((@sublist Int) ((0 : Int)) (left) (l)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (l))))) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_7 := by
  unfold longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_7
  left
  intro l nums numsSize tails_cur i len x left right H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have he : right = left := by omega
  have hp : UpperBoundPartition (sublist 0 len tails_cur) len x left left := by
    simpa only [he] using H18
  have hk : 0 ≤ left ∧ left < numsSize := by omega
  have hsplice := splice_eq tails_cur left x numsSize H5 hk
  Exists tails_cur
  rw [hsplice]
  entailer!

private noncomputable def canonical_lengthOfLNDS_entail_wit_8_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize (((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (len + 1)) ” &&
  “ ((len + 1) <= (i + 1)) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (len + 1)) ” &&
  “ (right = left) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((len + 1)) (tails_cur)) (len + 1)) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) (tails_cur)) (len + 1)) ” &&
  “ (LNDSOptimalLength l (i + 1) (len + 1)) ” &&
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) (tails_cur)) (len + 1)) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  TT && emp 
|--
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1)) ” &&
  “ (LNDSOptimalLength l (i + 1) (len + 1)) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1)) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1)) ” &&
  “ (((@Zlength Int) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) = numsSize) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_8_1 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_8_1 := by
  change canonical_lengthOfLNDS_entail_wit_8_1
  unfold canonical_lengthOfLNDS_entail_wit_8_1
  right
  intro l numsSize tails_old i len x left right H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have hp:=updated_facts l tails_old i len left (len+1) x numsSize H4 H5 ⟨H6,H7⟩ ⟨H11,H12,H9⟩ H10 (by omega) H14 H15 H17 H16 H18
  rw[H1] at hp
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_8_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize (((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= (i + 1)) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= len) ” &&
  “ (right = left) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDSOptimalLength l (i + 1) len) ” &&
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  TT && emp 
|--
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len) ” &&
  “ (LNDSOptimalLength l (i + 1) len) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len) ” &&
  “ (((@Zlength Int) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) = numsSize) ”
  &&  emp
)

theorem proof_of_lengthOfLNDS_entail_wit_8_2 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_8_2 := by
  change canonical_lengthOfLNDS_entail_wit_8_2
  unfold canonical_lengthOfLNDS_entail_wit_8_2
  right
  intro l numsSize tails_old i len x left right H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have hp:=updated_facts l tails_old i len left len x numsSize H4 H5 ⟨H6,H7⟩ ⟨H11,H12,H9⟩ H10 (by omega) H14 H15 H17 H16 H18
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2,hh.2⟩

private noncomputable def canonical_lengthOfLNDS_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (LNDSLength l len) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tails" ) ) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (naive_C_Rules.IntArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (LNDSLength l len) ”
  &&  (naive_C_Rules.IntArray.undef_full ( &( "tails" ) ) 100000)
)

theorem proof_of_lengthOfLNDS_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal.lengthOfLNDS_entail_wit_10 := by
  change canonical_lengthOfLNDS_entail_wit_10
  unfold canonical_lengthOfLNDS_entail_wit_10
  right
  intro l numsSize tails_cur i len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hp:LNDSLength l len := by
    change LNDSLengthPrefix l (Zlength l) len
    have he:i=Zlength l := by omega
    rw[←he]
    exact H12
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (naive_C_Rules.IntArray.full_to_undef_full (&("tails")) numsSize tails_cur)
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("tails")) numsSize)
  sep_apply (naive_C_Rules.IntArray.undef_seg_merge_to_undef_full (&("tails")) 0 numsSize 100000 ⟨by omega,by omega⟩)
  simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_proof_manual
