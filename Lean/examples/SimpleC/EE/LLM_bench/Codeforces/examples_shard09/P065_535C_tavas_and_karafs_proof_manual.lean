import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_range_sum_return_wit_1 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  TT && emp 
|--
  “ ((Z.quot ((retval + retval_2) * ((r - l) + 1)) 2) = (Z.quot ((((A + ((l - 1) * B)) + A) + ((r - 1) * B)) * ((r - l) + 1)) 2)) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (A + ((r - 1) * B)))) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 2000000)) ,
  TT && emp 
|--
  “ ((Z.quot (((A + ((l - 1) * B)) + (A + ((r - 1) * B))) * ((r - l) + 1)) 2) = (Z.quot ((((A + ((l - 1) * B)) + A) + ((r - 1) * B)) * ((r - l) + 1)) 2)) ”
  &&  emp
)

theorem proof_of_range_sum_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.range_sum_return_wit_1 := by
  change canonical_range_sum_return_wit_1
  unfold canonical_range_sum_return_wit_1
  right
  intro A B l r retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9
  have he:A+(l-1)*B+(A+(r-1)*B)=A+(l-1)*B+A+(r-1)*B := by ring
  rw[he]
  intro state hh
  exact ⟨rfl,hh.2⟩

private noncomputable def canonical_answer_query_safety_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

theorem proof_of_answer_query_safety_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_safety_wit_5 := by
  change canonical_answer_query_safety_wit_5
  unfold canonical_answer_query_safety_wit_5
  right
  intro A B l t m ans lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hmid:=mid_bounds lo hi H1
  intro state hh
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_answer_query_safety_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
)

theorem proof_of_answer_query_safety_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_safety_wit_14 := by
  change canonical_answer_query_safety_wit_14
  unfold canonical_answer_query_safety_wit_14
  right
  intro A B l t m ans lo hi retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hmid:=mid_bounds lo hi H5
  intro state hh
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_answer_query_entail_wit_1 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  TT && emp 
|--
  EX ans : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= l) ” &&
  “ (l <= 2000000) ” &&
  “ (l <= ans) ” &&
  “ (ans <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  TT && emp 
|--
  EX ans : Int,
  “ (l <= l) ” &&
  “ (l <= 2000000) ” &&
  “ (l <= ans) ” &&
  “ (ans <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans) ”
  &&  emp
)


theorem proof_of_answer_query_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_entail_wit_1 := by
  change canonical_answer_query_entail_wit_1
  unfold canonical_answer_query_entail_wit_1
  right
  intro A B l t m retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  obtain ⟨ans,hl,hu,hq⟩:=query_exists A B l t m H3 H5 H7 H9 H11 H10 (by omega)
  intro state hh
  exact ⟨ans,by change _≤_;omega,H8.trans (by change _≤_;omega),hl,hu,hq,hh.2⟩

private noncomputable def canonical_answer_query_entail_wit_2 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= (hi * 2)) ” &&
  “ ((hi * 2) <= 2000000) ” &&
  “ (l <= ans_2) ” &&
  “ (ans_2 <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (l <= (hi * 2)) ” &&
  “ ((hi * 2) <= 2000000) ” &&
  “ (l <= ans_2) ” &&
  “ (ans_2 <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

theorem proof_of_answer_query_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_entail_wit_2 := by
  change canonical_answer_query_entail_wit_2
  unfold canonical_answer_query_entail_wit_2
  right
  intro A B l t m ans hi retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hb:=height_index A B hi H3 H5 (by omega)
  intro state hh
  exact ⟨ans,by change _≤_;omega,by change _≤_;omega,H15,H16,H17,hh.2⟩

private noncomputable def canonical_answer_query_entail_wit_3 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= l) ” &&
  “ (l <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((hi - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) (PreH13 : (l <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (l <= ans)) (PreH16 : (ans <= 2000000)) (PreH17 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (l <= l) ” &&
  “ (l <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

theorem proof_of_answer_query_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_entail_wit_3 := by
  change canonical_answer_query_entail_wit_3
  unfold canonical_answer_query_entail_wit_3
  right
  intro A B l t m ans hi retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hub:=query_upper A B l t m hi ans H3 H5 H7 (by omega) (by omega) H13 H17 (by
    intro he
    have hc:=(eatable_iff A B l t m hi H3 H5 H7 (by omega) (by omega)).mp he
    omega)
  intro state hh
  exact ⟨ans,le_refl _,H15,by change _≤_;omega,H17,hh.2⟩

private noncomputable def canonical_answer_query_entail_wit_4 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (l <= lo)) (PreH12 : (lo <= ans)) (PreH13 : (ans <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= lo) ” &&
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= 1000000)) (PreH7 : (1 <= t)) (PreH8 : (t <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (l <= lo)) (PreH12 : (lo <= ans)) (PreH13 : (ans <= hi)) (PreH14 : (hi <= 2000000)) (PreH15 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)


theorem proof_of_answer_query_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_entail_wit_4 := by
  change canonical_answer_query_entail_wit_4
  unfold canonical_answer_query_entail_wit_4
  right
  intro A B l t m ans lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro state hh
  exact ⟨ans,H12,H13,H15,hh.2⟩

private noncomputable def canonical_answer_query_entail_wit_5_1 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 <= (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (hi <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 <= (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= ans_2) ” &&
  “ (ans_2 <= hi) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

theorem proof_of_answer_query_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_entail_wit_5_1 := by
  change canonical_answer_query_entail_wit_5_1
  unfold canonical_answer_query_entail_wit_5_1
  right
  intro A B l t m ans lo hi retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hmid:=mid_bounds lo hi H5
  have hquot:=total_quot A B l (lo+Z.quot (hi-lo+1) 2) H6 H8 H10 (by omega)
  rw[hquot] at H2
  have hf:Eatable A B l t m (lo+Z.quot (hi-lo+1) 2) :=
    (eatable_iff A B l t m _ H6 H8 H10 (by omega) (by omega)).mpr ⟨by omega,by omega,by nlinarith[H1]⟩
  have hle:=query_lower A B l t m _ ans H6 H8 H10 (by omega) (by omega) H20 hf
  intro state hh
  exact ⟨ans,by change _≤_;omega,hle,H18,H20,hh.2⟩

private noncomputable def canonical_answer_query_entail_wit_5_2 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= lo) ” &&
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

theorem proof_of_answer_query_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_entail_wit_5_2 := by
  change canonical_answer_query_entail_wit_5_2
  unfold canonical_answer_query_entail_wit_5_2
  right
  intro A B l t m ans lo hi retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hmid:=mid_bounds lo hi H3
  have hub:=query_upper A B l t m (lo+Z.quot (hi-lo+1) 2) ans H4 H6 H8 (by omega) (by omega) (by omega) H18 (by
    intro he
    have hc:=(eatable_iff A B l t m _ H4 H6 H8 (by omega) (by omega)).mp he
    omega)
  intro state hh
  exact ⟨ans,H15,by change _≤_;omega,by change _≤_;omega,H18,hh.2⟩

private noncomputable def canonical_answer_query_entail_wit_5_3 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ” &&
  “ (l <= lo) ” &&
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (t * m))) (PreH2 : (retval_2 = (Z.quot ((((A + ((l - 1) * B)) + A) + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)) * (((lo + (Z.quot ((hi - lo) + 1) 2)) - l) + 1)) 2))) (PreH3 : (retval <= t)) (PreH4 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH5 : (lo < hi)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= 1000000)) (PreH12 : (1 <= t)) (PreH13 : (t <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (l <= lo)) (PreH17 : (lo <= ans)) (PreH18 : (ans <= hi)) (PreH19 : (hi <= 2000000)) (PreH20 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  EX ans_2 : Int,
  “ (lo <= ans_2) ” &&
  “ (ans_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans_2) ”
  &&  emp
)

theorem proof_of_answer_query_entail_wit_5_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_entail_wit_5_3 := by
  change canonical_answer_query_entail_wit_5_3
  unfold canonical_answer_query_entail_wit_5_3
  right
  intro A B l t m ans lo hi retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hmid:=mid_bounds lo hi H5
  have hquot:=total_quot A B l (lo+Z.quot (hi-lo+1) 2) H6 H8 H10 (by omega)
  rw[hquot] at H2
  have hub:=query_upper A B l t m (lo+Z.quot (hi-lo+1) 2) ans H6 H8 H10 (by omega) (by omega) (by omega) H20 (by
    intro he
    have hc:=(eatable_iff A B l t m _ H6 H8 H10 (by omega) (by omega)).mp he
    nlinarith[hc.2.2])
  intro state hh
  exact ⟨ans,H17,by change _≤_;omega,by change _≤_;omega,H20,hh.2⟩

private noncomputable def canonical_answer_query_return_wit_1 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  “ ((-1) <= lo) ” &&
  “ (lo <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) lo) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  TT && emp 
|--
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) lo) ”
  &&  emp
)

theorem proof_of_answer_query_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_return_wit_1 := by
  change canonical_answer_query_return_wit_1
  unfold canonical_answer_query_return_wit_1
  right
  intro A B l t m ans lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have he:lo=ans:=by omega
  intro state hh
  exact ⟨he.symm ▸ H16,hh.2⟩

private noncomputable def canonical_answer_query_return_wit_2 : Prop :=
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  TT && emp 
|--
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) (-1)) ”
  &&  emp
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval > t)) (PreH2 : (retval = (A + ((l - 1) * B)))) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= 1000000)) (PreH9 : (1 <= t)) (PreH10 : (t <= 1000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000000)) ,
  TT && emp 
|--
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) (-1)) ”
  &&  emp
)


theorem proof_of_answer_query_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_return_wit_2 := by
  change canonical_answer_query_return_wit_2
  unfold canonical_answer_query_return_wit_2
  right
  intro A B l t m retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  exact ⟨query_minus A B l t m H3 H5 H7 (by omega) (by omega) (by omega),hh.2⟩

private noncomputable def canonical_answer_query_partial_solve_wit_3_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= l)) (PreH7 : (l <= 1000000)) (PreH8 : (1 <= t)) (PreH9 : (t <= 1000000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000000)) (PreH12 : (l <= lo)) (PreH13 : (lo <= ans)) (PreH14 : (ans <= hi)) (PreH15 : (hi <= 2000000)) (PreH16 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000) ” &&
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (t <= 9223372036854775807)) (PreH5 : (l <= 9223372036854775807)) (PreH6 : (B <= 9223372036854775807)) (PreH7 : (A <= 9223372036854775807)) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH9 : (hi >= (-9223372036854775808))) (PreH10 : (lo >= (-9223372036854775808))) (PreH11 : (m >= (-9223372036854775808))) (PreH12 : (t >= (-9223372036854775808))) (PreH13 : (l >= (-9223372036854775808))) (PreH14 : (B >= (-9223372036854775808))) (PreH15 : (A >= (-9223372036854775808))) (PreH16 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH17 : (lo < hi)) (PreH18 : (1 <= A)) (PreH19 : (A <= 1000000)) (PreH20 : (1 <= B)) (PreH21 : (B <= 1000000)) (PreH22 : (1 <= l)) (PreH23 : (l <= 1000000)) (PreH24 : (1 <= t)) (PreH25 : (t <= 1000000)) (PreH26 : (1 <= m)) (PreH27 : (m <= 1000000)) (PreH28 : (l <= lo)) (PreH29 : (lo <= ans)) (PreH30 : (ans <= hi)) (PreH31 : (hi <= 2000000)) (PreH32 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000) ”
)


theorem proof_of_answer_query_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_partial_solve_wit_3_pure := by
  change canonical_answer_query_partial_solve_wit_3_pure
  unfold canonical_answer_query_partial_solve_wit_3_pure
  right
  intro A B l t m ans lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hmid:=mid_bounds lo hi H17
  intro state hh
  constructor <;> change _≤_ <;> omega

private noncomputable def canonical_answer_query_partial_solve_wit_4_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= t)) (PreH2 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH3 : (lo < hi)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= 1000000)) (PreH10 : (1 <= t)) (PreH11 : (t <= 1000000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000000)) (PreH14 : (l <= lo)) (PreH15 : (lo <= ans)) (PreH16 : (ans <= hi)) (PreH17 : (hi <= 2000000)) (PreH18 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (A : Int) (B : Int) (l : Int) (t : Int) (m : Int) (ans : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (t <= 9223372036854775807)) (PreH5 : (l <= 9223372036854775807)) (PreH6 : (B <= 9223372036854775807)) (PreH7 : (A <= 9223372036854775807)) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH9 : (hi >= (-9223372036854775808))) (PreH10 : (lo >= (-9223372036854775808))) (PreH11 : (m >= (-9223372036854775808))) (PreH12 : (t >= (-9223372036854775808))) (PreH13 : (l >= (-9223372036854775808))) (PreH14 : (B >= (-9223372036854775808))) (PreH15 : (A >= (-9223372036854775808))) (PreH16 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH17 : (retval <= t)) (PreH18 : (retval = (A + (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) * B)))) (PreH19 : (lo < hi)) (PreH20 : (1 <= A)) (PreH21 : (A <= 1000000)) (PreH22 : (1 <= B)) (PreH23 : (B <= 1000000)) (PreH24 : (1 <= l)) (PreH25 : (l <= 1000000)) (PreH26 : (1 <= t)) (PreH27 : (t <= 1000000)) (PreH28 : (1 <= m)) (PreH29 : (m <= 1000000)) (PreH30 : (l <= lo)) (PreH31 : (lo <= ans)) (PreH32 : (ans <= hi)) (PreH33 : (hi <= 2000000)) (PreH34 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) ans)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "t" ) )) # Int64 |-> (t))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (l <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)


theorem proof_of_answer_query_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.answer_query_partial_solve_wit_4_pure := by
  change canonical_answer_query_partial_solve_wit_4_pure
  unfold canonical_answer_query_partial_solve_wit_4_pure
  right
  intro A B l t m ans lo hi retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hmid:=mid_bounds lo hi H19
  intro state hh
  change _≤_
  omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))))) ,
  (naive_C_Rules.Int64Array.full ql n left_limits)
  ** (naive_C_Rules.Int64Array.full qt n times)
  ** (naive_C_Rules.Int64Array.full qm n maxima)
  ** (naive_C_Rules.Int64Array.full_shape out n)
|--
  EX result : (List Int),
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (result)) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.full ql n left_limits)
  ** (naive_C_Rules.Int64Array.full qt n times)
  ** (naive_C_Rules.Int64Array.full qm n maxima)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (0 : Int) result)
  ** (naive_C_Rules.Int64Array.undef_seg out (0 : Int) n)
) ∨
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (out : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000)))) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))))) ,
  (naive_C_Rules.Int64Array.full_shape out n)
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (QueryAnswer A B (Znth k queries __default) (Znth k (@List.nil Int) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.undef_seg out (0 : Int) n)
)


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro queries left_limits times maxima A B n out __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  exact ⟨fun k hk=>by omega,rfl,naive_C_Rules.Int64Array.undef_full_to_undef_seg out n state (naive_C_Rules.Int64Array.full_shape_to_undef_full out n state hh)⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) (result ++ (retval :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) n)
  ** (naive_C_Rules.Int64Array.full qm n maxima)
  ** (naive_C_Rules.Int64Array.full qt n times)
  ** (naive_C_Rules.Int64Array.full ql n left_limits)
|--
  EX result_2 : (List Int),
  “ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default)))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (result_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (QueryAnswer A B (Znth k queries __default) (Znth k result_2 (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.full ql n left_limits)
  ** (naive_C_Rules.Int64Array.full qt n times)
  ** (naive_C_Rules.Int64Array.full qm n maxima)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) result_2)
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) n)
) ∨
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (result : (List Int)) (i : Int) (retval : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : ((-1) <= retval)) (PreH2 : (retval <= 2000000)) (PreH3 : (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i left_limits (0 : Int))) ((Znth i times (0 : Int))))) ((Znth i maxima (0 : Int)))) retval)) (PreH4 : (i < n)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH12 : (((@Zlength Int) (left_limits)) = n)) (PreH13 : (((@Zlength Int) (times)) = n)) (PreH14 : (((@Zlength Int) (maxima)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (QueryAnswer A B (Znth k queries __default) (Znth k (result ++ (retval :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((result ++ (retval :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro queries left_limits times maxima A B n result i retval __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hi:0≤i ∧ i<n:=⟨H17,H4⟩
  have hq:=H16 i hi
  have hf:QueryAnswer A B (Znth i queries __default) retval := by
    rw[hq.1.1,hq.1.2,hq.2] at H3
    exact H3
  intro state hh
  refine ⟨?_,?_,hh.2⟩
  · intro k hk
    by_cases he:k=i
    · subst k
      have hread:Znth i (result++[retval]) 0=retval := by
        rw[←H19]
        exact app_Znth2 0 result [retval] (Zlength result) (by omega) |>.trans (by rw[Int.sub_self];rfl)
      rw[hread]
      exact hf
    · have hread:Znth k (result++[retval]) 0=Znth k result 0:=ListLib.app_Znth1 0 result [retval] k (by change 0≤k ∧ k<Zlength result;omega)
      rw[hread]
      exact H20 k (by omega)
  · rw[Zlength_app,H19]
    rfl

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (naive_C_Rules.Int64Array.full ql n left_limits)
  ** (naive_C_Rules.Int64Array.full qt n times)
  ** (naive_C_Rules.Int64Array.full qm n maxima)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i result)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.Spec  A B queries result_2) ”
  &&  (naive_C_Rules.Int64Array.full ql n left_limits)
  ** (naive_C_Rules.Int64Array.full qt n times)
  ** (naive_C_Rules.Int64Array.full qm n maxima)
  ** (naive_C_Rules.Int64Array.full out n result_2)
) ∨
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (n : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.Spec  A B queries result) ”
  &&  emp
)


theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro queries left_limits times maxima A B n result i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro state hh
  refine ⟨⟨by omega,?_⟩,hh.2⟩
  intro k hk
  rw[←Znth_indep queries k __default ((0,0),0) hk]
  exact H17 k (by omega)

private noncomputable def canonical_solver_partial_solve_wit_4_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH9 : (((@Zlength Int) (left_limits)) = n)) (PreH10 : (((@Zlength Int) (times)) = n)) (PreH11 : (((@Zlength Int) (maxima)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (((@Zlength Int) (result)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (naive_C_Rules.Int64Array.full qm n maxima)
  ** (naive_C_Rules.Int64Array.full qt n times)
  ** (naive_C_Rules.Int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i result)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  “ ((Znth i maxima (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i maxima (0 : Int))) ” &&
  “ ((Znth i times (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i times (0 : Int))) ” &&
  “ ((Znth i left_limits (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i left_limits (0 : Int))) ”
) ∨
(
forall (queries : (List ((Int × Int) × Int))) (left_limits : (List Int)) (times : (List Int)) (maxima : (List Int)) (A : Int) (B : Int) (ql : Int) (qt : Int) (qm : Int) (n : Int) (out : Int) (result : (List Int)) (i : Int) ,
forall (__default : ((Int × Int) × Int)),
forall (PreH1 : (B <= 9223372036854775807)) (PreH2 : (A <= 9223372036854775807)) (PreH3 : (B >= (-9223372036854775808))) (PreH4 : (A >= (-9223372036854775808))) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (1 <= A)) (PreH11 : (A <= 1000000)) (PreH12 : (1 <= B)) (PreH13 : (B <= 1000000)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength ((Int × Int) × Int)) (queries)))) (PreH17 : (((@Zlength Int) (left_limits)) = n)) (PreH18 : (((@Zlength Int) (times)) = n)) (PreH19 : (((@Zlength Int) (maxima)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth k queries __default))) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((Znth k left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default)))))) ∧ ((Znth k times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth k queries __default))))))) ∧ ((Znth k maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth k queries __default))))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (((@Zlength Int) (result)) = i)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (QueryAnswer A B (Znth k queries __default) (Znth k result (0 : Int))))) ,
  (naive_C_Rules.Int64Array.full qm n maxima)
  ** (naive_C_Rules.Int64Array.full qt n times)
  ** (naive_C_Rules.Int64Array.full ql n left_limits)
  ** ((( &( "A" ) )) # Int64 |-> (A))
  ** ((( &( "B" ) )) # Int64 |-> (B))
  ** ((( &( "ql" ) )) # Ptr |-> (ql))
  ** ((( &( "qt" ) )) # Ptr |-> (qt))
  ** ((( &( "qm" ) )) # Ptr |-> (qm))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i result)
  ** (naive_C_Rules.Int64Array.undef_seg out i n)
|--
  “ (1 <= (Znth i left_limits (0 : Int))) ” &&
  “ ((Znth i left_limits (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i times (0 : Int))) ” &&
  “ ((Znth i times (0 : Int)) <= 1000000) ” &&
  “ (1 <= (Znth i maxima (0 : Int))) ” &&
  “ ((Znth i maxima (0 : Int)) <= 1000000) ”
)


theorem proof_of_solver_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_goal.solver_partial_solve_wit_4_pure := by
  change canonical_solver_partial_solve_wit_4_pure
  unfold canonical_solver_partial_solve_wit_4_pure
  right
  intro queries left_limits times maxima A B ql qt qm n out result i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  have hq:=H20 i ⟨H22,H9⟩
  have he:=H21 i ⟨H22,H9⟩
  intro state hh
  exact ⟨by change 1≤_;omega,by change _≤1000000;omega,by change 1≤_;omega,by change _≤1000000;omega,by change 1≤_;omega,by change _≤1000000;omega⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_proof_manual
