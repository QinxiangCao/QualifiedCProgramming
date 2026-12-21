import SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem value_bounds (l : List Int) (i : Int) (hi:0≤i ∧ i<Zlength l) (hlo:Forall (fun x=>1≤x) l) (hhi:Forall (fun x=>x≤10000) l) : 1≤Znth i l 0 ∧ Znth i l 0≤10000 := ⟨(Forall_Znth _ 0 l).mp hlo i hi,(Forall_Znth _ 0 l).mp hhi i hi⟩

private noncomputable def canonical_maxSumIncreasingSequence_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) ”
)

theorem proof_of_maxSumIncreasingSequence_safety_wit_6 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_safety_wit_6 := by
  change canonical_maxSumIncreasingSequence_safety_wit_6
  unfold canonical_maxSumIncreasingSequence_safety_wit_6
  right
  intro l nums numsSize d i j ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hd:=H14 j ⟨H8,by omega⟩
  have hv:=value_bounds l i ⟨by omega,by omega⟩ H16 H17
  intro state hh
  constructor <;> change _ ≤ _ <;> simp only[Int.sub_zero] <;> simp only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) 1 100000)
|--
  EX d : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= numsSize) ” &&
  “ (1 <= (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((Znth (0 : Int) l (0 : Int)) <= (1 * 10000)) ” &&
  “ (((@Zlength Int) (d)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d 1) ” &&
  “ (MSISBestSoFar l 1 (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) 1 d)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) 1 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : ((Znth (0 : Int) l (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth (0 : Int) l (0 : Int)) >= INT_MIN)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
|--
  EX d : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= numsSize) ” &&
  “ (1 <= (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((Znth (0 : Int) l (0 : Int)) <= (1 * 10000)) ” &&
  “ (((@Zlength Int) (d)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d 1) ” &&
  “ (MSISBestSoFar l 1 (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) 1 d)
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_1 := by
  change canonical_maxSumIncreasingSequence_entail_wit_1
  unfold canonical_maxSumIncreasingSequence_entail_wit_1
  right
  intro l numsSize H1 H2 H3 H4 H5 H6 H7
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hv:=value_bounds l 0 ⟨by omega,by omega⟩ H6 H7
  have hp:=initial l (by omega)
  have hb:∀ k,0≤k ∧ k<1 → 1≤Znth k [Znth 0 l 0] 0 ∧ Znth k [Znth 0 l 0] 0≤(k+1)*10000 := by
    intro k hk
    have he:k=0 := by omega
    subst k
    rw[Znth0_cons];omega
  Exists [Znth 0 l 0]
  sep_apply (naive_C_Rules.IntArray.seg_single (&("dp")) 0 (Znth 0 l 0))
  entailer!

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
  ** (naive_C_Rules.IntArray.full nums numsSize l)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISInnerProgress l (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) i (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (((@Zlength Int) ((d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_2 := by
  change canonical_maxSumIncreasingSequence_entail_wit_2
  unfold canonical_maxSumIncreasingSequence_entail_wit_2
  right
  intro l numsSize d i ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have hv:=value_bounds l i ⟨by omega,by omega⟩ H13 H14
  have hb:∀ k,0≤k ∧ k<i+1 → 1≤Znth k (d++[Znth i l 0]) 0 ∧ Znth k (d++[Znth i l 0]) 0≤(k+1)*10000 := by
    intro k hk
    by_cases he:k=i
    · rw[he];rw[show Znth i (d++[Znth i l 0]) 0=Znth i l 0 by simpa only[H9] using LIS.snoc_last d (Znth i l 0)];omega
    · rw[LIS.snoc_old d (Znth i l 0) k ⟨hk.1,by omega⟩];exact H10 k ⟨hk.1,by omega⟩
  exact ⟨inner_initial l d i H9 H11,hb,by rw[LIS.snoc_length,H9];exact rfl,hh.2⟩

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) (d)))
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) (d)))
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_3_1 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_3_1 := by
  change canonical_maxSumIncreasingSequence_entail_wit_3_1
  unfold canonical_maxSumIncreasingSequence_entail_wit_3_1
  right
  intro l numsSize d i j ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only[Int.sub_zero] at H1 ⊢
  let ds:=replace_Znth i (Znth j d 0+Znth i l 0) d
  have hi:0≤i ∧ i<Zlength d := ⟨by omega,by omega⟩
  have hj:0≤j ∧ j<i := ⟨H9,H3⟩
  have hv:=value_bounds l i ⟨by omega,by omega⟩ H17 H18
  have hl:Zlength ds=i+1 := by rw[Zlength_replace_Znth];exact H14
  have hp:=inner_take l d i j hi hj H16 H2 H1
  have hb:∀ k,0≤k ∧ k<i+1 → 1≤Znth k ds 0 ∧ Znth k ds 0≤(k+1)*10000 := by
    intro k hk
    by_cases he:k=i
    · subst k
      rw[Znth_replace_Znth_Same 0 d i _ hi]
      have hh:=H15 j ⟨H9,by omega⟩;omega
    · rw[Znth_replace_Znth_Diff 0 d i k _ hi ⟨hk.1,by omega⟩ (by omega)]
      exact H15 k hk
  Exists ds
  sep_apply (naive_C_Rules.IntArray.full_to_seg (&("dp")) (i+1) ds)
  entailer!

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISInnerProgress l d i (j + 1)) ”
  &&  emp
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_3_2 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_3_2 := by
  change canonical_maxSumIncreasingSequence_entail_wit_3_2
  unfold canonical_maxSumIncreasingSequence_entail_wit_3_2
  right
  intro l numsSize d i j ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  simp only[Int.sub_zero] at H1
  exact ⟨inner_skip l d i j H16 H9 (Or.inr H1),hh.2⟩

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_3_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISInnerProgress l d i (j + 1)) ”
  &&  emp
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_3_3 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_3_3 := by
  change canonical_maxSumIncreasingSequence_entail_wit_3_3
  unfold canonical_maxSumIncreasingSequence_entail_wit_3_3
  right
  intro l numsSize d i j ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  exact ⟨inner_skip l d i j H15 H8 (Or.inl H1),hh.2⟩

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000))) (PreH11 : (MSISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH14 : (MSISInnerProgress l d i j)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d_2 (i + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000))) (PreH11 : (MSISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH14 : (MSISInnerProgress l d i j)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISDPTablePrefix l d (i + 1)) ”
  &&  emp
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_4 := by
  change canonical_maxSumIncreasingSequence_entail_wit_4
  unfold canonical_maxSumIncreasingSequence_entail_wit_4
  right
  intro l numsSize d i j ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  have he:j=i := by omega
  rw[he] at H14
  exact ⟨inner_complete l d i ⟨by omega,by omega⟩ H14,hh.2⟩

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= (Znth (i - (0 : Int)) d (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) d (0 : Int)) <= ((i + 1) * 10000)) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d_2 (i + 1)) ” &&
  “ (MSISBestSoFar l (i + 1) (Znth (i - (0 : Int)) d (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISBestSoFar l (i + 1) (Znth (i - (0 : Int)) d (0 : Int))) ”
  &&  emp
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_5_1 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_5_1 := by
  change canonical_maxSumIncreasingSequence_entail_wit_5_1
  unfold canonical_maxSumIncreasingSequence_entail_wit_5_1
  right
  intro l numsSize d i ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  simp only[Int.sub_zero] at H1 ⊢
  have hp:=best_step l d i ans ⟨by omega,by omega⟩ H9 H12
  rw[max_eq_right (show ans≤Znth i d 0 by omega)] at hp
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= ((i + 1) * 10000)) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d_2 (i + 1)) ” &&
  “ (MSISBestSoFar l (i + 1) ans) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISBestSoFar l (i + 1) ans) ”
  &&  emp
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_5_2 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_5_2 := by
  change canonical_maxSumIncreasingSequence_entail_wit_5_2
  unfold canonical_maxSumIncreasingSequence_entail_wit_5_2
  right
  intro l numsSize d i ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  simp only[Int.sub_zero] at H1 ⊢
  have hp:=best_step l d i ans ⟨by omega,by omega⟩ H9 H12
  rw[max_eq_left H1] at hp
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_maxSumIncreasingSequence_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (MSISMaximum l ans) ”
  &&  (naive_C_Rules.IntArray.full nums numsSize l)
  ** (naive_C_Rules.IntArray.undef_full ( &( "dp" ) ) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (naive_C_Rules.IntArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (MSISMaximum l ans) ”
  &&  (naive_C_Rules.IntArray.undef_full ( &( "dp" ) ) 100000)
)

theorem proof_of_maxSumIncreasingSequence_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal.maxSumIncreasingSequence_entail_wit_6 := by
  change canonical_maxSumIncreasingSequence_entail_wit_6
  unfold canonical_maxSumIncreasingSequence_entail_wit_6
  right
  intro l numsSize d i ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have he:i=numsSize := by omega
  have hp:MSISMaximum l ans := by change MSISPrefix l (Zlength l) ans;rw[H4,←he];exact H12
  sep_apply (naive_C_Rules.IntArray.seg_to_undef_seg (&("dp")) 0 i d)
  sep_apply (naive_C_Rules.IntArray.undef_seg_merge_to_undef_full (&("dp")) 0 i 100000 ⟨by omega,by omega⟩)
  simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_proof_manual
