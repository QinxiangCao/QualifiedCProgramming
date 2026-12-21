import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_solver_safety_wit_34 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_safety_wit_34 := by
  intro words_data rows words n scores c answer take sum score
  intro H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro _ _
  have hu := H20 H2
  change c * n ≤ 2147483647 ∧ -2147483648 ≤ c * n
  omega




set_option maxRecDepth 4000
set_option linter.unusedVariables false


namespace Str
export SimpleC.stdlib.string_lib (c_string string_length valid_string)
end Str
private theorem cstring_length (w:List Int) : Zlength (Str.c_string w)=Zlength w+1 := by
  rw[Str.c_string,Zlength_app]
  rfl
private theorem cstring_read (w:List Int) (i:Int) (hi:0≤i ∧ i<Zlength w) : Znth i (Str.c_string w) 0=Znth i w 0 :=
  Wood.append_read w [0] 0 i hi
private theorem split_concat (x lo mid hi:Int) (a b:List Int)
    (hr:lo≤mid ∧ mid≤hi) (ha:Zlength a=mid-lo) (hb:Zlength b=hi-mid) :
    naive_C_Rules.IntArray.seg x lo hi (a++b) |-- naive_C_Rules.IntArray.seg x lo mid a ** naive_C_Rules.IntArray.seg x mid hi b := by
  have h1:sublist 0 (mid-lo) (a++b)=a := by rw[←ha,sublist_app_exact1]
  have h2:sublist (mid-lo) (hi-lo) (a++b)=b := by
    rw[←ha,show hi-lo=Zlength a+Zlength b by omega,sublist_suffix]
  have hh:=naive_C_Rules.IntArray.seg_split_to_seg x lo mid hi (a++b) hr
  rw[h1,h2] at hh
  exact hh
private theorem split_three (x n c:Int) (a b z:List Int) (hn:0<n) (hc:0≤c ∧ c<5)
    (ha:Zlength a=c*n) (hb:Zlength b=n) (hz:Zlength z=(4-c)*n) :
    naive_C_Rules.IntArray.full x (5*n) (a++(b++z)) |--
    naive_C_Rules.IntArray.seg x 0 (c*n) a **
    naive_C_Rules.IntArray.full (x+(c*n)*sizeof(INT)) n b **
    naive_C_Rules.IntArray.seg x ((c+1)*n) (5*n) z := by
  have hcn:0≤c*n:=mul_nonneg hc.1 (le_of_lt hn)
  have hend:(c+1)*n≤5*n:=mul_le_mul_of_nonneg_right (by omega) (le_of_lt hn)
  sep_apply (naive_C_Rules.IntArray.full_to_seg x (5*n) (a++(b++z)))
  sep_apply (split_concat x 0 (c*n) (5*n) a (b++z) ⟨hcn,by nlinarith⟩ (by omega) (by rw[Zlength_app,hb,hz];ring))
  sep_apply (split_concat x (c*n) ((c+1)*n) (5*n) b z ⟨by nlinarith,hend⟩ (by nlinarith) (by nlinarith))
  have hh:=naive_C_Rules.IntArray.seg_to_full x (c*n) ((c+1)*n) b
  have he:(c+1)*n-c*n=n:=by ring
  rw[he] at hh
  change (naive_C_Rules.IntArray.seg x (c*n) ((c+1)*n) b |-- naive_C_Rules.IntArray.full (x+(c*n)*sizeof(INT)) n b) at hh
  sep_apply hh
  cancel
private theorem merge_three (x n c:Int) (a b z:List Int) (hn:0<n) (hc:0≤c ∧ c<5) :
    naive_C_Rules.IntArray.full (x+(c*n)*sizeof(INT)) n b **
    naive_C_Rules.IntArray.seg x 0 (c*n) a **
    naive_C_Rules.IntArray.seg x ((c+1)*n) (5*n) z |--
    naive_C_Rules.IntArray.full x (5*n) (a++(b++z)) := by
  have hcn:0≤c*n:=mul_nonneg hc.1 (le_of_lt hn)
  have hend:(c+1)*n≤5*n:=mul_le_mul_of_nonneg_right (by omega) (le_of_lt hn)
  have hh:naive_C_Rules.IntArray.full (x+(c*n)*sizeof(INT)) n b |-- naive_C_Rules.IntArray.seg x (c*n) ((c+1)*n) b := by
    have h:=(naive_C_Rules.IntArray.seg_0_shift x (c*n) ((c+1)*n) b).2
    rw[show (c+1)*n-c*n=n by ring] at h
    exact h
  sep_apply hh
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_seg x (c*n) ((c+1)*n) (5*n) b z ⟨by nlinarith,hend⟩)
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_seg x 0 (c*n) (5*n) a (b++z) ⟨hcn,by nlinarith⟩)
  have hf:=naive_C_Rules.IntArray.seg_to_full x 0 (5*n) (a++(b++z))
  simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using hf

private noncomputable def canonical_solver_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  “ (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  “ (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_safety_wit_7 := by
  change canonical_solver_safety_wit_7
  unfold canonical_solver_safety_wit_7
  right
  intro words_data rows words n score_mem cnt_data row_ptr i len j score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have hb:=count_state_bound (Znth i words_data []) j (Znth j (Str.c_string (Znth i words_data [])) 0-97) cnt_data H24 ⟨H1,H2⟩
  have hl:=total_length_row words_data i (by omega)
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  “ (((2 * (Znth c cnt_data (0 : Int))) - len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * (Znth c cnt_data (0 : Int))) - len)) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  “ (((2 * (Znth c cnt_data (0 : Int))) - len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * (Znth c cnt_data (0 : Int))) - len)) ”
)

theorem proof_of_solver_safety_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_safety_wit_15 := by
  change canonical_solver_safety_wit_15
  unfold canonical_solver_safety_wit_15
  right
  intro words_data rows words n score_mem cnt_data row_ptr i len c score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hb:=count_state_bound (Znth i words_data []) len c cnt_data H21 ⟨H16,H5⟩
  have hl:=total_length_row words_data i (by omega)
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_16 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  “ ((2 * (Znth c cnt_data (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * (Znth c cnt_data (0 : Int)))) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  “ ((2 * (Znth c cnt_data (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * (Znth c cnt_data (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_safety_wit_16 := by
  change canonical_solver_safety_wit_16
  unfold canonical_solver_safety_wit_16
  right
  intro words_data rows words n score_mem cnt_data row_ptr i len c score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hb:=count_state_bound (Znth i words_data []) len c cnt_data H21 ⟨H16,H5⟩
  have hl:=total_length_row words_data i (by omega)
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_28 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (naive_C_Rules.IntArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (naive_C_Rules.IntArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_28 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_safety_wit_28 := by
  change canonical_solver_safety_wit_28
  unfold canonical_solver_safety_wit_28
  right
  intro words_data rows words n scores c answer take sum score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hb:=H15 (c*n+take) ⟨H18,H19 H1⟩
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_safety_wit_32 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (naive_C_Rules.IntArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (naive_C_Rules.IntArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_32 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_safety_wit_32 := by
  change canonical_solver_safety_wit_32
  unfold canonical_solver_safety_wit_32
  right
  intro words_data rows words n scores c answer take sum score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hb:=H16 (c*n+take) ⟨H19,H20 H2⟩
  intro state hh
  constructor <;> change _≤_ <;> norm_num only[INT_MAX,INT_MIN] <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength (List Int)) (words_data)))) (PreH3 : (((@Zlength (List Int)) (words_data)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default)))))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (n = ((@Zlength (List Int)) (words_data)))) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX)))) ,
  (naive_C_Rules.IntArray.undef_full retval (5 * n))
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
|--
  EX score_mem : (List (Option Int)),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data (0 : Int) score_mem) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.mixed_full retval (5 * n) score_mem)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength (List Int)) (words_data)))) (PreH3 : (((@Zlength (List Int)) (words_data)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default)))))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (n = ((@Zlength (List Int)) (words_data)))) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX)))) ,
  (naive_C_Rules.IntArray.undef_full retval (5 * n))
|--
  EX score_mem : (List (Option Int)),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data (0 : Int) score_mem) ”
  &&  (naive_C_Rules.IntArray.mixed_full retval (5 * n) score_mem)
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro words_data rows n retval __default H1 H2 H3 H4 H5 H6 H7 H8 H9
  have hm:=build_initial words_data
  rw[←H7] at hm
  have hc:∀k q,((0≤k ∧ k<n) ∧ 0≤q) ∧ q<Zlength (Znth k words_data [])→97≤Znth q (Znth k words_data []) 0 ∧ Znth q (Znth k words_data []) 0≤101 := by
    intro k q hk
    apply H5 k q
    rw[Znth_indep words_data k __default [] (by omega)]
    exact ⟨⟨⟨hk.1.1.1,by omega⟩,hk.1.2⟩,hk.2⟩
  intro state hh
  refine ⟨repeat_Z (none:Option Int) (5*n),H7,?_,?_,H6,hc,H8,H9,?_,?_,by change Zlength _=5*n;have hl:=hm.1;omega,hm,?_⟩
  · change 1≤n;omega
  · change n≤200000;omega
  · exact le_refl (0:Int)
  · change (0:Int)≤n;omega
  · exact naive_C_Rules.IntArray.undef_full_to_mixed_full retval (5*n) state hh

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (i : Int) (score : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  EX score_mem_2 : (List (Option Int)), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data i score_mem_2) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.CharArray.full row_ptr_2 (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (row_ptr_2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (naive_C_Rules.CharArray.full row_ptr_2 ((@Zlength Int) ((Znth i rows __default))) (Znth i rows __default))
|--
  (naive_C_Rules.CharArray.full row_ptr_2 (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro words_data rows n score_mem i row_ptr_2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hr:Znth i rows __default=Str.c_string (Znth i words_data []) := by
    rw[Znth_indep rows i __default [] (by omega)]
    exact (H8 i ⟨H9,H1⟩).1.1
  rw[hr,cstring_length]
  exact fun state hh=>hh

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (s : Int) (i : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 ((@repeat_Z Int) ((0 : Int)) (5)))
  ** ( SimpleC.stdlib.string_lib.store_string  s ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i s rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (s))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  EX score_mem_2 : (List (Option Int)), EX cnt_data : (List Int), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (retval = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < retval)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem_2) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (0 : Int) cnt_data) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.CharArray.full row_ptr_2 (retval + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem_2)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (0 : Int) ((@repeat_Z Int) ((0 : Int)) (5))) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (5)))) = 5) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ (retval = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro words_data rows n score_mem i retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hnon:=Zlength_nonneg (Znth i words_data [])
  change retval=Zlength (Znth i words_data []) at H1
  intro state hh
  refine ⟨count_initial _,rfl,?_,?_,H1,hh.2⟩
  · change 0≤retval;omega
  · intro q hq
    change 0≤q ∧ q<Zlength (Znth i words_data []) at hq
    rw[cstring_read _ q hq]
    exact H6 i q ⟨⟨⟨H9,H10⟩,hq.1⟩,hq.2⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : (j < len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97)) ” &&
  “ ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5) ” &&
  “ (len <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j < len) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= len) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j < len)) (PreH10 : (n = ((@Zlength (List Int)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= len)) (PreH23 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH24 : (((@Zlength Int) (cnt_data)) = 5)) (PreH25 : (ScoreBuildState words_data i score_mem)) (PreH26 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  TT && emp 
|--
  “ ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5) ” &&
  “ ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro words_data rows n score_mem cnt_data i len j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  have hc:=H20 j ⟨H21,H9⟩
  intro state hh
  exact ⟨by change _<_;omega,by change _≤_;omega,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 ((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data)))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  EX score_mem_2 : (List (Option Int)), EX cnt_data_2 : (List Int), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= len) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data_2)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem_2) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (j + 1) cnt_data_2) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.CharArray.full row_ptr_2 (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem_2)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (j + 1) ((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data)))) = 5) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro words_data rows n score_mem cnt_data i len j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have hi:0≤j ∧ j<Zlength (Znth i words_data []):=by omega
  have hc:=H12 i j ⟨⟨⟨H15,H16⟩,hi.1⟩,hi.2⟩
  have hs:=count_step (Znth i words_data []) j cnt_data hi H24 hc
  rw[cstring_read _ j hi]
  intro state hh
  exact ⟨hs,hs.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  EX score_mem_2 : (List (Option Int)), EX cnt_data_2 : (List Int), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 5) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data_2)) = 5) ” &&
  “ (ScoreRowState words_data i (0 : Int) score_mem_2) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data_2) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.CharArray.full row_ptr_2 (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem_2)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data) ” &&
  “ (ScoreRowState words_data i (0 : Int) score_mem) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro words_data rows n score_mem cnt_data i len j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have he:j=len:=by omega
  subst j
  intro state hh
  exact ⟨H18,row_start words_data i score_mem H17,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((0 : Int) <= ((c * n) + i)) ” &&
  “ (((c * n) + i) < (5 * n)) ” &&
  “ (len <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (c < 5) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 5) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreRowState words_data i c score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : (c <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (c >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (c < 5)) (PreH10 : (n = ((@Zlength (List Int)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH20 : ((0 : Int) <= c)) (PreH21 : (c <= 5)) (PreH22 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH23 : (((@Zlength Int) (cnt_data)) = 5)) (PreH24 : (ScoreRowState words_data i c score_mem)) (PreH25 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  TT && emp 
|--
  “ (((c * n) + i) < (5 * n)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro words_data rows n score_mem cnt_data i len c H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  have hb:=flat_index n c i (by omega) ⟨H20,H9⟩ ⟨H17,H18⟩
  intro state hh
  exact ⟨hb.2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (naive_C_Rules.IntArray.mixed_full score (5 * n) ((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem)))
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
|--
  EX score_mem_2 : (List (Option Int)), EX cnt_data_2 : (List Int), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 5) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data_2)) = 5) ” &&
  “ (ScoreRowState words_data i (c + 1) score_mem_2) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data_2) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (naive_C_Rules.CharArray.full row_ptr_2 (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem_2)
  ** (naive_C_Rules.IntArray.full ( &( "cnt" ) ) 5 cnt_data_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  TT && emp 
|--
  “ (ScoreRowState words_data i (c + 1) ((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem))) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem)))) = (5 * n)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro words_data rows n score_mem cnt_data i len c H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hc:=count_finished (Znth i words_data []) cnt_data (by rw[←H15];exact H21) c ⟨H16,H5⟩
  rw[←H15] at hc
  have hs:=row_step words_data i c score_mem (by omega) ⟨H16,H5⟩ H20
  rw[←H6,←hc] at hs
  intro state hh
  exact ⟨hs,by change Zlength _=5*n;have hl:=hs.1;omega,hh.2⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  EX score_mem_2 : (List (Option Int)),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data (i + 1) score_mem_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
|--
  “ (ScoreBuildState words_data (i + 1) score_mem) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro words_data rows words n score_mem cnt_data row_ptr i len c H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hc:c=5:=by omega
  subst c
  have hs:=row_finish words_data i score_mem H16
  have hr:Znth i rows []=Str.c_string (Znth i words_data []):=(H8 i ⟨H9,H10⟩).1.1
  have hl:Zlength (Znth i rows [])=len+1:=by rw[hr,cstring_length,H11]
  have hm:=naive_C_Rules.CharPtrArray2.missing_i_merge_to_full words i n row_ptr rows (Znth i rows []) ⟨H9,H10⟩
  change (((words+i*sizeof(PTR)) # Ptr |-> row_ptr) ** naive_C_Rules.CharArray.full row_ptr (Zlength (Znth i rows [])) (Znth i rows []) ** naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows |-- naive_C_Rules.CharPtrArray2.full words n (replace_Znth i (Znth i rows []) rows)) at hm
  rw[replace_Znth_Znth] at hm
  rw[hl,hr] at hm
  sep_apply hm
  intro state hh
  exact ⟨hs,hh⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (i : Int) (score : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  EX scores : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (ScoreTable words_data scores) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (score : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  EX scores : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (ScoreTable words_data scores) ”
  &&  (naive_C_Rules.IntArray.full score (5 * n) scores)
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro words_data rows n score_mem i score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hi:i=Zlength words_data:=by omega
  rw[hi] at H12
  obtain ⟨scores,hm,hs⟩:=mixed_complete words_data score_mem (by omega) H12
  rw[hm]
  intro state hh
  exact ⟨scores,H2,H3,H4,H5,H7,by change Zlength scores=5*n;rw[H2];exact hs.1,hs,naive_C_Rules.IntArray.mixed_full_to_full score (5*n) scores state hh⟩

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 5) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (0 : Int) scores_2) ” &&
  “ (AnswerState words_data (0 : Int) (0 : Int)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ” &&
  “ (AnswerState words_data (0 : Int) (0 : Int)) ” &&
  “ (PreparedScoreTable words_data (0 : Int) scores) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  right
  intro words_data rows n scores H1 H2 H3 H4 H5 H6 H7
  have hp:=table_prepared words_data scores H7
  have hb:=prepared_bounds words_data scores 0 (by omega) hp H4
  rw[←H1] at hb
  intro state hh
  exact ⟨hb,answer_initial words_data,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores)
|--
  EX before : (List Int), EX block : (List Int), EX after : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (PreparedScoreTable words_data c (before ++ (block ++ after))) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (((@Zlength Int) (before)) = (c * n)) ” &&
  “ (((@Zlength Int) (block)) = n) ” &&
  “ (((@Zlength Int) (after)) = (((5 - c) - 1) * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000))) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.seg score (0 : Int) (c * n) before)
  ** (naive_C_Rules.IntArray.full (score + ((c * n) * sizeof(INT))) n block)
  ** (naive_C_Rules.IntArray.seg score ((c + 1) * n) (5 * n) after)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (naive_C_Rules.IntArray.full score (5 * n) scores)
|--
  EX before : (List Int), EX block : (List Int), EX after : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (PreparedScoreTable words_data c (before ++ (block ++ after))) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (((@Zlength Int) (before)) = (c * n)) ” &&
  “ (((@Zlength Int) (block)) = n) ” &&
  “ (((@Zlength Int) (after)) = (((5 - c) - 1) * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000))) ”
  &&  (naive_C_Rules.IntArray.seg score (0 : Int) (c * n) before)
  ** (naive_C_Rules.IntArray.full (score + ((c * n) * sizeof(INT))) n block)
  ** (naive_C_Rules.IntArray.seg score ((c + 1) * n) (5 * n) after)
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  right
  intro words_data rows n scores c answer score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have ht:=triple_split scores n c (by omega) ⟨H7,H1⟩ H11
  let before:=sublist 0 (c*n) scores
  let block:=sublist (c*n) ((c+1)*n) scores
  let after:=sublist ((c+1)*n) (5*n) scores
  have hbnd:∀p,0≤p ∧ p<Zlength block→ -200000≤Znth p block 0 ∧ Znth p block 0≤200000 := by
    intro p hp
    have hbl:Zlength block=n:=ht.2.2.1
    have hr:Znth p block 0=Znth (c*n+p) scores 0 := by
      rw[Znth_sublist 0 _ p _ scores (mul_nonneg H7 (by omega)) (by constructor <;> nlinarith),Int.add_comm p]
    rw[hr]
    exact H14 (c*n+p) (flat_index n c p (by omega) ⟨H7,H1⟩ (by omega))
  have hsplit:=split_three score n c before block after (by omega) ⟨H7,H1⟩ ht.2.1 ht.2.2.1 ht.2.2.2
  rw[←ht.1] at hsplit
  intro state hh
  exact ⟨before,block,after,H2,H3,H4,H5,H6,H7,H1,H9,H10,by rw[←ht.1];exact H12,H13,ht.2.1,ht.2.2.1,by change Zlength after=(5-c-1)*n;have hz:=ht.2.2.2;dsimp only[after];nlinarith,hbnd,hsplit state hh⟩

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (before : (List Int)) (contents : (List Int)) (after : (List Int)) (c : Int) (answer : Int) (score : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation contents sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (n = ((@Zlength (List Int)) (words_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((TotalLength (words_data)) <= 200000)) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c < 5)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= n)) (PreH13 : (PreparedScoreTable words_data c (before ++ (contents ++ after)))) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (((@Zlength Int) (before)) = (c * n))) (PreH16 : (((@Zlength Int) (contents)) = n)) (PreH17 : (((@Zlength Int) (after)) = (((5 - c) - 1) * n))) (PreH18 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (contents)))) -> (((-200000) <= ((@Znth Int) (p) (contents) ((0 : Int)))) ∧ (((@Znth Int) (p) (contents) ((0 : Int))) <= 200000)))) ,
  (naive_C_Rules.IntArray.full (score + ((c * n) * sizeof(INT))) n sorted)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.seg score (0 : Int) (c * n) before)
  ** (naive_C_Rules.IntArray.seg score ((c + 1) * n) (5 * n) after)
|--
  EX scores : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (before : (List Int)) (contents : (List Int)) (after : (List Int)) (c : Int) (answer : Int) (score : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation contents sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (n = ((@Zlength (List Int)) (words_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((TotalLength (words_data)) <= 200000)) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c < 5)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= n)) (PreH13 : (PreparedScoreTable words_data c (before ++ (contents ++ after)))) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (((@Zlength Int) (before)) = (c * n))) (PreH16 : (((@Zlength Int) (contents)) = n)) (PreH17 : (((@Zlength Int) (after)) = (((5 - c) - 1) * n))) (PreH18 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (contents)))) -> (((-200000) <= ((@Znth Int) (p) (contents) ((0 : Int)))) ∧ (((@Znth Int) (p) (contents) ((0 : Int))) <= 200000)))) ,
  (naive_C_Rules.IntArray.full (score + ((c * n) * sizeof(INT))) n sorted)
  ** (naive_C_Rules.IntArray.seg score (0 : Int) (c * n) before)
  ** (naive_C_Rules.IntArray.seg score ((c + 1) * n) (5 * n) after)
|--
  EX scores : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ”
  &&  (naive_C_Rules.IntArray.full score (5 * n) scores)
)

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  right
  intro words_data rows n before contents after c answer score sorted H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hs:=prepared_sort words_data before contents sorted after c (by omega) ⟨H9,H10⟩ (by rw[←H4];exact H15) (by omega) (by omega) H13 H1 H2
  have hb:=prepared_bounds words_data (before++(sorted++after)) (c+1) (by omega) hs.1 H7
  rw[←H4] at hb
  have hm:=merge_three score n c before sorted after (by omega) ⟨H9,H10⟩
  intro state hh
  exact ⟨before++(sorted++after),H4,H5,H6,H7,H8,H9,H10,H11,H12,by change Zlength _=5*n;rw[H4];exact hs.1.1,hs.1,H14,by have hd:=hs.2;rw[←H4] at hd;exact hd,hb,hm state hh⟩

private noncomputable def canonical_solver_entail_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data (c + 1) scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ((c * n) + (0 : Int))) ” &&
  “ (((0 : Int) < n) -> (((c * n) + (0 : Int)) < (5 * n))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 200000) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2)) (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data (c + 1) scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  TT && emp 
|--
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) (0 : Int) (0 : Int)) ” &&
  “ (((0 : Int) < n) -> (((c * n) + (0 : Int)) < (5 * n))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_14 := by
  change canonical_solver_entail_wit_14
  unfold canonical_solver_entail_wit_14
  right
  intro words_data rows n scores c answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hb:=flat_index n c 0 (by omega) ⟨H6,H7⟩ (by omega)
  intro state hh
  exact ⟨prefix_initial _,fun _=>hb.2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (naive_C_Rules.IntArray.full score (5 * n) scores)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ” &&
  “ ((0 : Int) <= (take + 1)) ” &&
  “ ((take + 1) <= n) ” &&
  “ ((0 : Int) <= ((c * n) + (take + 1))) ” &&
  “ (((take + 1) < n) -> (((c * n) + (take + 1)) < (5 * n))) ” &&
  “ ((0 : Int) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ” &&
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= 200000) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2)) (take + 1) (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  TT && emp 
|--
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) (take + 1) (sum + (Znth ((c * n) + take) scores (0 : Int)))) ” &&
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= 200000) ” &&
  “ (((take + 1) < n) -> (((c * n) + (take + 1)) < (5 * n))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_15 := by
  change canonical_solver_entail_wit_15
  unfold canonical_solver_entail_wit_15
  right
  intro words_data rows n scores c answer take sum H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hb:=block_info words_data scores (c+1) c ⟨H8,H9⟩ H13
  rw[←H3] at hb
  have hread:=hb.2.2 take ⟨H17,H2⟩
  have hp:=prefix_advance (sublist (c*n) ((c+1)*n) scores) take sum (by rw[hb.2.1];exact H2) H23 (by rw[hread];exact H1)
  rw[hread] at hp
  have hupper:=sorted_prefix_upper words_data (97+c) (sublist (c*n) ((c+1)*n) scores) (take+1) hb.1 hp.1
  have he:=hp.2.1
  have hi:take+1<n→c*n+(take+1)<5*n:=fun h=>(flat_index n c (take+1) (by omega) ⟨H8,H9⟩ (by omega)).2
  intro state hh
  exact ⟨hp,by change _≤200000;omega,hi,hh.2⟩

private noncomputable def canonical_solver_entail_wit_16_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ ((0 : Int) <= take) ” &&
  “ (take <= n) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= 200000) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2)) take sum) ” &&
  “ (LetterBest words_data (97 + c) take) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  TT && emp 
|--
  “ (LetterBest words_data (97 + c) take) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_16_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_16_1 := by
  change canonical_solver_entail_wit_16_1
  unfold canonical_solver_entail_wit_16_1
  right
  intro words_data rows n scores c answer take sum H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hb:=block_info words_data scores (c+1) c ⟨H7,H8⟩ H12
  rw[←H2] at hb
  have hs:=letter_best words_data (97+c) (sublist (c*n) ((c+1)*n) scores) take sum hb.1 H14 H22 (Or.inl (by omega))
  intro state hh
  exact ⟨hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_16_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (naive_C_Rules.IntArray.full score (5 * n) scores)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ ((0 : Int) <= take) ” &&
  “ (take <= n) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= 200000) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2)) take sum) ” &&
  “ (LetterBest words_data (97 + c) take) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  TT && emp 
|--
  “ (LetterBest words_data (97 + c) take) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_16_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_16_2 := by
  change canonical_solver_entail_wit_16_2
  unfold canonical_solver_entail_wit_16_2
  right
  intro words_data rows n scores c answer take sum H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hb:=block_info words_data scores (c+1) c ⟨H8,H9⟩ H13
  rw[←H3] at hb
  have hs:=letter_best words_data (97+c) (sublist (c*n) ((c+1)*n) scores) take sum hb.1 H15 H23 (Or.inr ⟨by omega,by rw[hb.2.2 take ⟨H17,H2⟩];exact H1⟩)
  intro state hh
  exact ⟨hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_17_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 5) ” &&
  “ ((0 : Int) <= take) ” &&
  “ (take <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data (c + 1) take) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ” &&
  “ (AnswerState words_data (c + 1) take) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_17_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_17_1 := by
  change canonical_solver_entail_wit_17_1
  unfold canonical_solver_entail_wit_17_1
  right
  intro words_data rows n scores c answer take sum H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hp:=answer_step words_data c answer take ⟨H7,H8⟩ H17 H19
  rw[max_eq_right (by omega:answer≤take)] at hp
  have hb:=prepared_bounds words_data scores (c+1) (by omega) H16 H5
  rw[←H2] at hb
  intro state hh
  exact ⟨hb,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_17_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data (c + 1) answer) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ” &&
  “ (AnswerState words_data (c + 1) answer) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_17_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_entail_wit_17_2 := by
  change canonical_solver_entail_wit_17_2
  unfold canonical_solver_entail_wit_17_2
  right
  intro words_data rows n scores c answer take sum H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hp:=answer_step words_data c answer take ⟨H7,H8⟩ H17 H19
  rw[max_eq_left H1] at hp
  have hb:=prepared_bounds words_data scores (c+1) (by omega) H16 H5
  rw[←H2] at hb
  intro state hh
  exact ⟨hb,hp,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib.Spec  words_data answer) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib.Spec  words_data answer) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro words_data rows n scores c answer H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have he:c=5:=by omega
  subst c
  intro state hh
  exact ⟨answer_final words_data answer H13,hh.2⟩

private noncomputable def canonical_solver_partial_solve_wit_2_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH11 : (ScoreBuildState words_data i score_mem)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n = ((@Zlength (List Int)) (words_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((TotalLength (words_data)) <= 200000)) (PreH9 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH10 : (((@Zlength (List Int)) (rows)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (ScoreBuildState words_data i score_mem)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (naive_C_Rules.CharArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (naive_C_Rules.IntArray.mixed_full score (5 * n) score_mem)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX) ”
)

theorem proof_of_solver_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal.solver_partial_solve_wit_2_pure := by
  change canonical_solver_partial_solve_wit_2_pure
  unfold canonical_solver_partial_solve_wit_2_pure
  right
  intro words_data rows words n score_mem row_ptr i score H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hr:=H11 i ⟨H12,H13⟩
  intro state hh
  exact ⟨hr.1.2,hr.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_proof_manual
