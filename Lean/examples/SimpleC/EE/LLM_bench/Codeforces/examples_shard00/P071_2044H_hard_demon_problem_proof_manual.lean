import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_rect_safety_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ”
)


theorem proof_of_rect_safety_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.rect_safety_wit_1 := by
  change canonical_rect_safety_wit_1
  unfold canonical_rect_safety_wit_1
  right
  intro values bound p stride x1 y1 x2 y2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hb:=H20 x1 y1 x2 y2 (by omega) (by omega) (by omega) (by omega)
  have hi:=H21 x1 y1 x2 y2 (by omega) (by omega) (by omega) (by omega)
  dsimp only at hi
  unfold RectLookup at hb
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_rect_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int)))) ”
)


theorem proof_of_rect_safety_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.rect_safety_wit_6 := by
  change canonical_rect_safety_wit_6
  unfold canonical_rect_safety_wit_6
  right
  intro values bound p stride x1 y1 x2 y2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hb:=H20 x1 y1 x2 y2 (by omega) (by omega) (by omega) (by omega)
  have hi:=H21 x1 y1 x2 y2 (by omega) (by omega) (by omega) (by omega)
  dsimp only at hi
  unfold RectLookup at hb
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_rect_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int)))) ”
)


theorem proof_of_rect_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.rect_safety_wit_10 := by
  change canonical_rect_safety_wit_10
  unfold canonical_rect_safety_wit_10
  right
  intro values bound p stride x1 y1 x2 y2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hb:=H20 x1 y1 x2 y2 (by omega) (by omega) (by omega) (by omega)
  have hi:=H21 x1 y1 x2 y2 (by omega) (by omega) (by omega) (by omega)
  dsimp only at hi
  unfold RectLookup at hb
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_rect_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : (2 <= stride)) (PreH2 : (stride <= 2001)) (PreH3 : (1 <= x1)) (PreH4 : (x1 <= x2)) (PreH5 : (x2 < stride)) (PreH6 : (1 <= y1)) (PreH7 : (y1 <= y2)) (PreH8 : (y2 < stride)) (PreH9 : ((0 : Int) <= bound)) (PreH10 : (bound <= 4002000000000000)) (PreH11 : (((@Zlength Int) (values)) = (stride * stride))) (PreH12 : (RectanglesBounded values stride bound)) (PreH13 : (RectIntermediatesSafe values stride)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full p (stride * stride) values)
|--
  “ ((0 : Int) <= ((x2 * stride) + y2)) ” &&
  “ (((x2 * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x1 - 1) * stride) + y2)) ” &&
  “ ((((x1 - 1) * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x2 * stride) + y1) - 1)) ” &&
  “ ((((x2 * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1)) ” &&
  “ (((((x1 - 1) * stride) + y1) - 1) < (stride * stride)) ” &&
  “ (2 <= stride) ” &&
  “ (stride <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < stride) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < stride) ” &&
  “ ((0 : Int) <= bound) ” &&
  “ (bound <= 4002000000000000) ” &&
  “ (((@Zlength Int) (values)) = (stride * stride)) ” &&
  “ (RectanglesBounded values stride bound) ” &&
  “ (RectIntermediatesSafe values stride) ”
  &&  ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (int64Array.full p (stride * stride) values)
) ∨
(
forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : (y2 <= INT_MAX)) (PreH2 : (x2 <= INT_MAX)) (PreH3 : (y1 <= INT_MAX)) (PreH4 : (x1 <= INT_MAX)) (PreH5 : (stride <= INT_MAX)) (PreH6 : (y2 >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : (y1 >= INT_MIN)) (PreH9 : (x1 >= INT_MIN)) (PreH10 : (stride >= INT_MIN)) (PreH11 : (2 <= stride)) (PreH12 : (stride <= 2001)) (PreH13 : (1 <= x1)) (PreH14 : (x1 <= x2)) (PreH15 : (x2 < stride)) (PreH16 : (1 <= y1)) (PreH17 : (y1 <= y2)) (PreH18 : (y2 < stride)) (PreH19 : ((0 : Int) <= bound)) (PreH20 : (bound <= 4002000000000000)) (PreH21 : (((@Zlength Int) (values)) = (stride * stride))) (PreH22 : (RectanglesBounded values stride bound)) (PreH23 : (RectIntermediatesSafe values stride)) ,
  TT && emp 
|--
  “ (((((x1 - 1) * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((((x2 * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((((x1 - 1) * stride) + y2) < (stride * stride)) ” &&
  “ (((x2 * stride) + y2) < (stride * stride)) ”
  &&  emp
)


theorem proof_of_rect_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.rect_entail_wit_1 := by
  change canonical_rect_entail_wit_1
  unfold canonical_rect_entail_wit_1
  right
  intro values bound stride x1 y1 x2 y2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hb0:=flat_bound stride x2 y2 (by omega) (by omega) (by omega)
  have hb69:=flat_bound stride (x1-1) y2 (by omega) (by omega) (by omega)
  have hb143:=flat_bound stride x2 (y1-1) (by omega) (by omega) (by omega)
  have hb218:=flat_bound stride (x1-1) (y1-1) (by omega) (by omega) (by omega)
  intro state hh
  refine ⟨?_,?_,?_,?_,hh.2⟩ <;> change _< _ <;> omega

private noncomputable def canonical_rect_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) = (RectLookup (values) (stride) (x1) (y1) (x2) (y2))) ” &&
  “ ((0 : Int) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ” &&
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= bound) ”
  &&  (int64Array.full p (stride * stride) values)
) ∨
(
forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  TT && emp 
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= bound) ” &&
  “ ((0 : Int) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ” &&
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) = (RectLookup (values) (stride) (x1) (y1) (x2) (y2))) ”
  &&  emp
)


theorem proof_of_rect_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.rect_return_wit_1 := by
  change canonical_rect_return_wit_1
  unfold canonical_rect_return_wit_1
  right
  intro values bound stride x1 y1 x2 y2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hb:=H20 x1 y1 x2 y2 (by omega) (by omega) (by omega) (by omega)
  have hi:=H21 x1 y1 x2 y2 (by omega) (by omega) (by omega) (by omega)
  dsimp only at hi
  unfold RectLookup at hb
  intro state hh
  exact ⟨hb.2,hb.1,rfl,hh.2⟩

private noncomputable def canonical_solver_safety_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_11 := by
  change canonical_solver_safety_wit_11
  unfold canonical_solver_safety_wit_11
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_12 := by
  change canonical_solver_safety_wit_12
  unfold canonical_solver_safety_wit_12
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_13 := by
  change canonical_solver_safety_wit_13
  unfold canonical_solver_safety_wit_13
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_16 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_16 := by
  change canonical_solver_safety_wit_16
  unfold canonical_solver_safety_wit_16
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_17 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_17 := by
  change canonical_solver_safety_wit_17
  unfold canonical_solver_safety_wit_17
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_18 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_18 := by
  change canonical_solver_safety_wit_18
  unfold canonical_solver_safety_wit_18
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_19 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i)) ”
)


theorem proof_of_solver_safety_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_19 := by
  change canonical_solver_safety_wit_19
  unfold canonical_solver_safety_wit_19
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_22 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_22 := by
  change canonical_solver_safety_wit_22
  unfold canonical_solver_safety_wit_22
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_23 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_23 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_23 := by
  change canonical_solver_safety_wit_23
  unfold canonical_solver_safety_wit_23
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_24 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int)))) ”
)


theorem proof_of_solver_safety_wit_24 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_24 := by
  change canonical_solver_safety_wit_24
  unfold canonical_solver_safety_wit_24
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_25 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j)) ”
)


theorem proof_of_solver_safety_wit_25 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_25 := by
  change canonical_solver_safety_wit_25
  unfold canonical_solver_safety_wit_25
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l S cells i j sum row col H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hup:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) j (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+j=i*S+j-S by ring] at hup
  have hleft:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) i (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show i*S+(j-1)=i*S+j-1 by ring] at hleft
  have hcorner:=known_bounds matrix_data sum_l row_l col_l n S (i*S+j) (i-1) (j-1) (by omega) H26 H34 H41 (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*S+(j-1)=i*S+j-S-1 by ring] at hcorner
  have hx:=H34 ((i-1)*n+j-1) ⟨by omega,by omega⟩
  have hxi:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*i ∧ Znth ((i-1)*n+j-1) matrix_data 0*i ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-i by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  have hxj:0 ≤ Znth ((i-1)*n+j-1) matrix_data 0*j ∧ Znth ((i-1)*n+j-1) matrix_data 0*j ≤ 2000000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-j by omega) (show 0 ≤ Znth ((i-1)*n+j-1) matrix_data 0 by omega)]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_50 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval))) ”
)


theorem proof_of_solver_safety_wit_50 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_50 := by
  change canonical_solver_safety_wit_50
  unfold canonical_solver_safety_wit_50
  right
  intro matrix_data queries_data raw_queries n matrix q queries out values values_2 values_3 result S cells i x1 y1 x2 y2 sum row col retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hsafe:=H40
  dsimp only[QueryArithmeticSafe] at hsafe
  rw[←H7] at hsafe
  rw[←H4] at hsafe
  rw[←H1] at hsafe
  have hsmb:0 ≤ retval ∧ retval ≤ 4000000000000:=by have hh:=H9;norm_num only[Z.pow] at hh;omega
  have hprod:0 ≤ x1*retval ∧ x1*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-x1 by omega) hsmb.1]
  have hprody:0 ≤ (y1-1)*retval ∧ (y1-1)*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y1-1) by omega) hsmb.1]
  have hprodrow:0 ≤ (y2-y1+1)*(retval_2-x1*retval) ∧ (y2-y1+1)*(retval_2-x1*retval) ≤ 8000000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsafe.1.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y2-y1+1) by omega) hsafe.1.1]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_51 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((y1 - 1) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((y1 - 1) * retval)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((y1 - 1) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((y1 - 1) * retval)) ”
)


theorem proof_of_solver_safety_wit_51 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_51 := by
  change canonical_solver_safety_wit_51
  unfold canonical_solver_safety_wit_51
  right
  intro matrix_data queries_data raw_queries n matrix q queries out values values_2 values_3 result S cells i x1 y1 x2 y2 sum row col retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hsafe:=H40
  dsimp only[QueryArithmeticSafe] at hsafe
  rw[←H7] at hsafe
  rw[←H4] at hsafe
  rw[←H1] at hsafe
  have hsmb:0 ≤ retval ∧ retval ≤ 4000000000000:=by have hh:=H9;norm_num only[Z.pow] at hh;omega
  have hprod:0 ≤ x1*retval ∧ x1*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-x1 by omega) hsmb.1]
  have hprody:0 ≤ (y1-1)*retval ∧ (y1-1)*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y1-1) by omega) hsmb.1]
  have hprodrow:0 ≤ (y2-y1+1)*(retval_2-x1*retval) ∧ (y2-y1+1)*(retval_2-x1*retval) ≤ 8000000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsafe.1.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y2-y1+1) by omega) hsafe.1.1]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_53 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3)) ”
)


theorem proof_of_solver_safety_wit_53 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_53 := by
  change canonical_solver_safety_wit_53
  unfold canonical_solver_safety_wit_53
  right
  intro matrix_data queries_data raw_queries n matrix q queries out values values_2 values_3 result S cells i x1 y1 x2 y2 sum row col retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hsafe:=H40
  dsimp only[QueryArithmeticSafe] at hsafe
  rw[←H7] at hsafe
  rw[←H4] at hsafe
  rw[←H1] at hsafe
  have hsmb:0 ≤ retval ∧ retval ≤ 4000000000000:=by have hh:=H9;norm_num only[Z.pow] at hh;omega
  have hprod:0 ≤ x1*retval ∧ x1*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-x1 by omega) hsmb.1]
  have hprody:0 ≤ (y1-1)*retval ∧ (y1-1)*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y1-1) by omega) hsmb.1]
  have hprodrow:0 ≤ (y2-y1+1)*(retval_2-x1*retval) ∧ (y2-y1+1)*(retval_2-x1*retval) ≤ 8000000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsafe.1.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y2-y1+1) by omega) hsafe.1.1]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_54 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((y2 - y1) + 1) * (retval_2 - (x1 * retval)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((y2 - y1) + 1) * (retval_2 - (x1 * retval)))) ”
)


theorem proof_of_solver_safety_wit_54 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_54 := by
  change canonical_solver_safety_wit_54
  unfold canonical_solver_safety_wit_54
  right
  intro matrix_data queries_data raw_queries n matrix q queries out values values_2 values_3 result S cells i x1 y1 x2 y2 sum row col retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hsafe:=H40
  dsimp only[QueryArithmeticSafe] at hsafe
  rw[←H7] at hsafe
  rw[←H4] at hsafe
  rw[←H1] at hsafe
  have hsmb:0 ≤ retval ∧ retval ≤ 4000000000000:=by have hh:=H9;norm_num only[Z.pow] at hh;omega
  have hprod:0 ≤ x1*retval ∧ x1*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-x1 by omega) hsmb.1]
  have hprody:0 ≤ (y1-1)*retval ∧ (y1-1)*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y1-1) by omega) hsmb.1]
  have hprodrow:0 ≤ (y2-y1+1)*(retval_2-x1*retval) ∧ (y2-y1+1)*(retval_2-x1*retval) ≤ 8000000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsafe.1.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y2-y1+1) by omega) hsafe.1.1]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_55 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((retval_2 - (x1 * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval_2 - (x1 * retval))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((retval_2 - (x1 * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval_2 - (x1 * retval))) ”
)


theorem proof_of_solver_safety_wit_55 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_55 := by
  change canonical_solver_safety_wit_55
  unfold canonical_solver_safety_wit_55
  right
  intro matrix_data queries_data raw_queries n matrix q queries out values values_2 values_3 result S cells i x1 y1 x2 y2 sum row col retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hsafe:=H40
  dsimp only[QueryArithmeticSafe] at hsafe
  rw[←H7] at hsafe
  rw[←H4] at hsafe
  rw[←H1] at hsafe
  have hsmb:0 ≤ retval ∧ retval ≤ 4000000000000:=by have hh:=H9;norm_num only[Z.pow] at hh;omega
  have hprod:0 ≤ x1*retval ∧ x1*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-x1 by omega) hsmb.1]
  have hprody:0 ≤ (y1-1)*retval ∧ (y1-1)*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y1-1) by omega) hsmb.1]
  have hprodrow:0 ≤ (y2-y1+1)*(retval_2-x1*retval) ∧ (y2-y1+1)*(retval_2-x1*retval) ≤ 8000000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsafe.1.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y2-y1+1) by omega) hsafe.1.1]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_safety_wit_56 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((x1 * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x1 * retval)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((x1 * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x1 * retval)) ”
)


theorem proof_of_solver_safety_wit_56 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_safety_wit_56 := by
  change canonical_solver_safety_wit_56
  unfold canonical_solver_safety_wit_56
  right
  intro matrix_data queries_data raw_queries n matrix q queries out values values_2 values_3 result S cells i x1 y1 x2 y2 sum row col retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  have hsafe:=H40
  dsimp only[QueryArithmeticSafe] at hsafe
  rw[←H7] at hsafe
  rw[←H4] at hsafe
  rw[←H1] at hsafe
  have hsmb:0 ≤ retval ∧ retval ≤ 4000000000000:=by have hh:=H9;norm_num only[Z.pow] at hh;omega
  have hprod:0 ≤ x1*retval ∧ x1*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-x1 by omega) hsmb.1]
  have hprody:0 ≤ (y1-1)*retval ∧ (y1-1)*retval ≤ 8000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsmb.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y1-1) by omega) hsmb.1]
  have hprodrow:0 ≤ (y2-y1+1)*(retval_2-x1*retval) ∧ (y2-y1+1)*(retval_2-x1*retval) ≤ 8000000000000000000:=by
    constructor
    · exact mul_nonneg (by omega) hsafe.1.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(y2-y1+1) by omega) hsafe.1.1]
  intro state hh
  constructor <;> change _ ≤ _ <;> omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH7 : (MatrixValuesBounded matrix_data n)) (PreH8 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH12 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH13 : (RawQueriesEncode queries_data raw_queries)) ,
  (int64Array.full retval_3 ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full retval_2 ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full retval ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  EX sum_l : (List Int), EX row_l : (List Int), EX col_l : (List Int),
  “ ((n + 1) = (n + 1)) ” &&
  “ (((n + 1) * (n + 1)) = ((n + 1) * (n + 1))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n (n + 1) (1 * (n + 1))) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full retval ((n + 1) * (n + 1)) sum_l)
  ** (int64Array.full retval_2 ((n + 1) * (n + 1)) row_l)
  ** (int64Array.full retval_3 ((n + 1) * (n + 1)) col_l)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH7 : (MatrixValuesBounded matrix_data n)) (PreH8 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH12 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH13 : (RawQueriesEncode queries_data raw_queries)) ,
  TT && emp 
|--
  “ (PrefixTables matrix_data ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) n (n + 1) (1 * (n + 1))) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro matrix_data queries_data raw_queries n q retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hp:=prefix_initial matrix_data n (n+1) (by omega)
  simp only[Int.one_mul]
  intro state hh
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l_2 row_l_2 col_l_2 n S ((i * S) + 1)) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  TT && emp 
|--
  “ (PrefixTables matrix_data sum_l row_l col_l n (n + 1) ((i * (n + 1)) + 1)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l S cells i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  subst S
  have hp:=prefix_zero_column matrix_data sum_l row_l col_l n (n+1) i (by omega) H15
  intro state hh
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cells <= UINT_MAX)) (PreH2 : (cells >= (0 : Int))) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (S >= INT_MIN)) (PreH11 : (q >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (j <= n)) (PreH14 : (S = (n + 1))) (PreH15 : (cells = (S * S))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : (1 <= q)) (PreH19 : (q <= 1000000)) (PreH20 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH21 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH22 : (MatrixValuesBounded matrix_data n)) (PreH23 : (QueriesBounded queries_data n)) (PreH24 : (RawQueriesEncode queries_data raw_queries)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= (n + 1))) (PreH29 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  TT && emp 
|--
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l S cells i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  have hb:=flat_bound n (i-1) (j-1) (by omega) (by omega) (by omega)
  intro state hh
  refine ⟨?_,hh.2⟩
  change _< _
  nlinarith

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH3 : (((i * S) + j) <= UINT_MAX)) (PreH4 : (((i * S) + j) >= (0 : Int))) (PreH5 : (j <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH12 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH13 : (cells <= UINT_MAX)) (PreH14 : (cells >= (0 : Int))) (PreH15 : (S <= INT_MAX)) (PreH16 : (q <= INT_MAX)) (PreH17 : (S >= INT_MIN)) (PreH18 : (q >= INT_MIN)) (PreH19 : (j <= n)) (PreH20 : (S = (n + 1))) (PreH21 : (cells = (S * S))) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : (1 <= q)) (PreH25 : (q <= 1000000)) (PreH26 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH27 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH28 : (MatrixValuesBounded matrix_data n)) (PreH29 : (QueriesBounded queries_data n)) (PreH30 : (RawQueriesEncode queries_data raw_queries)) (PreH31 : (1 <= i)) (PreH32 : (i <= n)) (PreH33 : (1 <= j)) (PreH34 : (j <= (n + 1))) (PreH35 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  TT && emp 
|--
  “ (((i * (n + 1)) + j) < (S * S)) ” &&
  “ ((((i * (n + 1)) + j) - 1) < (S * S)) ” &&
  “ ((((i * (n + 1)) + j) - (n + 1)) < (S * S)) ” &&
  “ (((((i * (n + 1)) + j) - (n + 1)) - 1) < (S * S)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l S cells i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  have hb:=flat_bound (n+1) i j (by omega) (by omega) (by omega)
  subst S
  intro state hh
  refine ⟨?_,?_,?_,?_,hh.2⟩ <;> change _< _ <;> omega

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l_2 row_l_2 col_l_2 n S ((i + 1) * S)) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  TT && emp 
|--
  “ (PrefixTables matrix_data sum_l row_l col_l n (n + 1) ((i + 1) * (n + 1))) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l S cells i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hj:j=n+1:=by omega
  subst j
  subst S
  have he:i*(n+1)+(n+1)=(i+1)*(n+1):=by ring
  rw[he] at H17
  intro state hh
  exact ⟨H17,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) (col_l)))
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l_2 row_l_2 col_l_2 n S ((i * S) + (j + 1))) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  TT && emp 
|--
  “ (PrefixTables matrix_data ((@replace_Znth Int) (((i * (n + 1)) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * (n + 1)) + j) - (n + 1)) sum_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) sum_l (0 : Int)))) (sum_l)) ((@replace_Znth Int) (((i * (n + 1)) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * (n + 1)) + j) - (n + 1)) row_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) row_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) row_l (0 : Int)))) (row_l)) ((@replace_Znth Int) (((i * (n + 1)) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * (n + 1)) + j) - (n + 1)) col_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) col_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) col_l (0 : Int)))) (col_l)) n (n + 1) ((i * (n + 1)) + (j + 1))) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l S cells i j H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  subst S
  have hrec:=prefix_cell_recurrence matrix_data sum_l row_l col_l n (n+1) i j (by omega) (by omega) H41
  have hp:=prefix_update matrix_data sum_l row_l col_l n (n+1) i j _ _ _ (by omega) (by omega) H41 hrec.1 hrec.2.1 hrec.2.2
  rw[show i*(n+1)+j+1=i*(n+1)+(j+1) by ring] at hp
  intro state hh
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (TablesReady matrix_data sum_l_2 row_l_2 col_l_2 n S) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  TT && emp 
|--
  “ (TablesReady matrix_data sum_l row_l col_l n (n + 1)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l S cells i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hi:i=n+1:=by omega
  subst i
  subst S
  have hp:=tables_ready matrix_data sum_l row_l col_l n (by omega) H10 H15
  intro state hh
  exact ⟨hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : (TablesReady matrix_data sum_l row_l col_l n S)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int), EX result : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (TablesReady matrix_data sum_l_2 row_l_2 col_l_2 n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result (0 : Int)) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) (0 : Int) result)
  ** (int64Array.undef_seg out (0 : Int) q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) ,
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : (TablesReady matrix_data sum_l row_l col_l n S)) ,
  TT && emp 
|--
  “ (OutputPrefix matrix_data n queries_data (@List.nil Int) (0 : Int)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l S cells H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro state hh
  exact ⟨output_zero matrix_data n queries_data,hh.2⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int), EX result_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < q) ” &&
  “ ((Znth (4 * i) raw_queries (0 : Int)) = ((zquad_1 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 1) raw_queries (0 : Int)) = ((zquad_2 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 2) raw_queries (0 : Int)) = ((zquad_3 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 3) raw_queries (0 : Int)) = ((zquad_4 ((Znth i queries_data __default))) + 1)) ” &&
  “ (1 <= (Znth (4 * i) raw_queries (0 : Int))) ” &&
  “ ((Znth (4 * i) raw_queries (0 : Int)) <= (Znth ((4 * i) + 2) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 2) raw_queries (0 : Int)) < S) ” &&
  “ (1 <= (Znth ((4 * i) + 1) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 1) raw_queries (0 : Int)) <= (Znth ((4 * i) + 3) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 3) raw_queries (0 : Int)) < S) ” &&
  “ (TablesReady matrix_data sum_l_2 row_l_2 col_l_2 n S) ” &&
  “ (RectanglesBounded sum_l_2 S (4 * (Z.pow (10) (12)))) ” &&
  “ (RectanglesBounded row_l_2 S 4002000000000000) ” &&
  “ (RectanglesBounded col_l_2 S 4002000000000000) ” &&
  “ (RectIntermediatesSafe sum_l_2 S) ” &&
  “ (RectIntermediatesSafe row_l_2 S) ” &&
  “ (RectIntermediatesSafe col_l_2 S) ” &&
  “ (QueryArithmeticSafe sum_l_2 row_l_2 col_l_2 S (Znth (4 * i) raw_queries (0 : Int)) (Znth ((4 * i) + 1) raw_queries (0 : Int)) (Znth ((4 * i) + 2) raw_queries (0 : Int)) (Znth ((4 * i) + 3) raw_queries (0 : Int))) ” &&
  “ (OutputPrefix matrix_data n queries_data result_2 i) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result_2)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  TT && emp 
|--
  “ (QueryArithmeticSafe sum_l row_l col_l (n + 1) (Znth (4 * i) raw_queries (0 : Int)) (Znth ((4 * i) + 1) raw_queries (0 : Int)) (Znth ((4 * i) + 2) raw_queries (0 : Int)) (Znth ((4 * i) + 3) raw_queries (0 : Int))) ” &&
  “ (RectIntermediatesSafe col_l (n + 1)) ” &&
  “ (RectIntermediatesSafe row_l (n + 1)) ” &&
  “ (RectIntermediatesSafe sum_l (n + 1)) ” &&
  “ (RectanglesBounded col_l (n + 1) 4002000000000000) ” &&
  “ (RectanglesBounded row_l (n + 1) 4002000000000000) ” &&
  “ (RectanglesBounded sum_l (n + 1) (4 * (Z.pow (10) (12)))) ” &&
  “ ((Znth ((4 * i) + 3) raw_queries (0 : Int)) < (n + 1)) ” &&
  “ ((Znth ((4 * i) + 1) raw_queries (0 : Int)) <= (Znth ((4 * i) + 3) raw_queries (0 : Int))) ” &&
  “ (1 <= (Znth ((4 * i) + 1) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 2) raw_queries (0 : Int)) < (n + 1)) ” &&
  “ ((Znth (4 * i) raw_queries (0 : Int)) <= (Znth ((4 * i) + 2) raw_queries (0 : Int))) ” &&
  “ (1 <= (Znth (4 * i) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 3) raw_queries (0 : Int)) = ((zquad_4 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 2) raw_queries (0 : Int)) = ((zquad_3 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 1) raw_queries (0 : Int)) = ((zquad_2 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth (4 * i) raw_queries (0 : Int)) = ((zquad_1 ((Znth i queries_data __default))) + 1)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l result S cells i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  subst S
  have hraw:=raw_nth queries_data raw_queries n i __default (by omega) H11 H12
  have hsafe:=H15.2.2.2.2.2.2.2 (Znth (4*i) raw_queries 0) (Znth (4*i+1) raw_queries 0) (Znth (4*i+2) raw_queries 0) (Znth (4*i+3) raw_queries 0) (by omega) (by omega) (by omega) (by omega)
  intro state hh
  refine ⟨hsafe,H15.2.2.2.2.2.2.1,H15.2.2.2.2.2.1,H15.2.2.2.2.1,H15.2.2.2.1,H15.2.2.1,?_,?_,?_,?_,?_,?_,?_,hraw.2.2.2.2.2,hraw.2.2.2.2.1,hraw.2.2.2.1,hraw.2.2.1,hh.2⟩
  · convert H15.2.1 using 1 <;> norm_num[Z.pow]
  all_goals first | (change _ ≤ _;omega) | (change _< _;omega)

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.seg out (0 : Int) (i + 1) (result ++ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int), EX result_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ (TablesReady matrix_data sum_l_2 row_l_2 col_l_2 n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result_2 (i + 1)) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) (i + 1) result_2)
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  TT && emp 
|--
  “ (OutputPrefix matrix_data n queries_data (result ++ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro matrix_data queries_data raw_queries n q values values_2 values_3 result S cells i x1 y1 x2 y2 retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41
  subst S
  have hi:0 ≤ i ∧ i< Zlength queries_data:=by omega
  have hq:=(Forall_Znth _ __default queries_data).mp H19 i hi
  have hv:=query_answer matrix_data values values_2 values_3 n (Znth i queries_data __default) H33.1 (by change _ ∧ _ ∧ _ at hq;exact ⟨hq.1.1,hq.1.2,hq.2.1⟩) (by change _ ∧ _ ∧ _ at hq;exact ⟨hq.2.2.1.1,hq.2.2.1.2,hq.2.2.2⟩)
  rw[←H23] at hv
  rw[←H24] at hv
  rw[←H25] at hv
  rw[←H26] at hv
  rw[←H7] at hv
  rw[←H4] at hv
  rw[←H1] at hv
  have hy2:zquad_4 (Znth i queries_data __default)=y2-1:=by omega
  have hy1:zquad_2 (Znth i queries_data __default)=y1-1:=by omega
  rw[hy2,hy1] at hv
  have hv':FlattenedWeightedSum matrix_data n (Znth i queries_data __default) ((y2-y1+1)*(retval_2-x1*retval)+retval_3-(y1-1)*retval):=by convert hv using 1 <;> ring
  intro state hh
  exact ⟨output_step matrix_data n queries_data result i _ __default hi H41 hv',hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
|--
  EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib.Spec  matrix_data n queries_data result_2) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.full out q result_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib.Spec  matrix_data n queries_data result) ”
  &&  emp
)


theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro matrix_data queries_data raw_queries n q sum_l row_l col_l result S cells i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hi:i=Zlength queries_data:=by omega
  subst i
  intro state hh
  exact ⟨output_complete matrix_data n queries_data result H16,hh.2⟩

private noncomputable def canonical_solver_partial_solve_wit_21_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= 4002000000000000)) (PreH4 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= (4 * (Z.pow (10) (12))))) (PreH7 : (S = (n + 1))) (PreH8 : (cells = (S * S))) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1000000)) (PreH13 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH14 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH15 : (MatrixValuesBounded matrix_data n)) (PreH16 : (QueriesBounded queries_data n)) (PreH17 : (RawQueriesEncode queries_data raw_queries)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < q)) (PreH20 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH21 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH22 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH23 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH24 : (1 <= x1)) (PreH25 : (x1 <= x2)) (PreH26 : (x2 < S)) (PreH27 : (1 <= y1)) (PreH28 : (y1 <= y2)) (PreH29 : (y2 < S)) (PreH30 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH31 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH32 : (RectanglesBounded row_l S 4002000000000000)) (PreH33 : (RectanglesBounded col_l S 4002000000000000)) (PreH34 : (RectIntermediatesSafe sum_l S)) (PreH35 : (RectIntermediatesSafe row_l S)) (PreH36 : (RectIntermediatesSafe col_l S)) (PreH37 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH38 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "cs" ) )) # Int64 |->_)
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (col_l)) = ((n + 1) * (n + 1))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval <= 9223372036854775807)) (PreH2 : (retval_2 <= 9223372036854775807)) (PreH3 : (retval >= (-9223372036854775808))) (PreH4 : (retval_2 >= (-9223372036854775808))) (PreH5 : (cells <= UINT_MAX)) (PreH6 : (cells >= (0 : Int))) (PreH7 : (y2 <= INT_MAX)) (PreH8 : (x2 <= INT_MAX)) (PreH9 : (y1 <= INT_MAX)) (PreH10 : (x1 <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (S <= INT_MAX)) (PreH13 : (q <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (y2 >= INT_MIN)) (PreH16 : (x2 >= INT_MIN)) (PreH17 : (y1 >= INT_MIN)) (PreH18 : (x1 >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (S >= INT_MIN)) (PreH21 : (q >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH24 : ((0 : Int) <= retval_2)) (PreH25 : (retval_2 <= 4002000000000000)) (PreH26 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH27 : ((0 : Int) <= retval)) (PreH28 : (retval <= (4 * (Z.pow (10) (12))))) (PreH29 : (S = (n + 1))) (PreH30 : (cells = (S * S))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= q)) (PreH34 : (q <= 1000000)) (PreH35 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH36 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH37 : (MatrixValuesBounded matrix_data n)) (PreH38 : (QueriesBounded queries_data n)) (PreH39 : (RawQueriesEncode queries_data raw_queries)) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < q)) (PreH42 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH43 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH44 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH45 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH46 : (1 <= x1)) (PreH47 : (x1 <= x2)) (PreH48 : (x2 < S)) (PreH49 : (1 <= y1)) (PreH50 : (y1 <= y2)) (PreH51 : (y2 < S)) (PreH52 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH53 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH54 : (RectanglesBounded row_l S 4002000000000000)) (PreH55 : (RectanglesBounded col_l S 4002000000000000)) (PreH56 : (RectIntermediatesSafe sum_l S)) (PreH57 : (RectIntermediatesSafe row_l S)) (PreH58 : (RectIntermediatesSafe col_l S)) (PreH59 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH60 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "cs" ) )) # Int64 |->_)
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (col_l)) = ((n + 1) * (n + 1))) ”
)


theorem proof_of_solver_partial_solve_wit_21_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_partial_solve_wit_21_pure := by
  change canonical_solver_partial_solve_wit_21_pure
  unfold canonical_solver_partial_solve_wit_21_pure
  right
  intro matrix_data queries_data raw_queries n matrix q queries out values values_2 col_l result S cells i x1 y1 x2 y2 sum row col retval retval_2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60
  subst S
  intro state hh
  exact H52.1.2.2.1

private noncomputable def canonical_solver_partial_solve_wit_22_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= (4 * (Z.pow (10) (12))))) (PreH4 : (S = (n + 1))) (PreH5 : (cells = (S * S))) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 1000000)) (PreH10 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH11 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH12 : (MatrixValuesBounded matrix_data n)) (PreH13 : (QueriesBounded queries_data n)) (PreH14 : (RawQueriesEncode queries_data raw_queries)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < q)) (PreH17 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH18 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH19 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH20 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH21 : (1 <= x1)) (PreH22 : (x1 <= x2)) (PreH23 : (x2 < S)) (PreH24 : (1 <= y1)) (PreH25 : (y1 <= y2)) (PreH26 : (y2 < S)) (PreH27 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH28 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH29 : (RectanglesBounded row_l S 4002000000000000)) (PreH30 : (RectanglesBounded col_l S 4002000000000000)) (PreH31 : (RectIntermediatesSafe sum_l S)) (PreH32 : (RectIntermediatesSafe row_l S)) (PreH33 : (RectIntermediatesSafe col_l S)) (PreH34 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH35 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "rs" ) )) # Int64 |->_)
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (row_l)) = ((n + 1) * (n + 1))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval <= 9223372036854775807)) (PreH2 : (retval >= (-9223372036854775808))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (y2 <= INT_MAX)) (PreH6 : (x2 <= INT_MAX)) (PreH7 : (y1 <= INT_MAX)) (PreH8 : (x1 <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (S <= INT_MAX)) (PreH11 : (q <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (y2 >= INT_MIN)) (PreH14 : (x2 >= INT_MIN)) (PreH15 : (y1 >= INT_MIN)) (PreH16 : (x1 >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (S >= INT_MIN)) (PreH19 : (q >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH22 : ((0 : Int) <= retval)) (PreH23 : (retval <= (4 * (Z.pow (10) (12))))) (PreH24 : (S = (n + 1))) (PreH25 : (cells = (S * S))) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= q)) (PreH29 : (q <= 1000000)) (PreH30 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH31 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH32 : (MatrixValuesBounded matrix_data n)) (PreH33 : (QueriesBounded queries_data n)) (PreH34 : (RawQueriesEncode queries_data raw_queries)) (PreH35 : ((0 : Int) <= i)) (PreH36 : (i < q)) (PreH37 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH38 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH39 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH40 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH41 : (1 <= x1)) (PreH42 : (x1 <= x2)) (PreH43 : (x2 < S)) (PreH44 : (1 <= y1)) (PreH45 : (y1 <= y2)) (PreH46 : (y2 < S)) (PreH47 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH48 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH49 : (RectanglesBounded row_l S 4002000000000000)) (PreH50 : (RectanglesBounded col_l S 4002000000000000)) (PreH51 : (RectIntermediatesSafe sum_l S)) (PreH52 : (RectIntermediatesSafe row_l S)) (PreH53 : (RectIntermediatesSafe col_l S)) (PreH54 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH55 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "rs" ) )) # Int64 |->_)
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (row_l)) = ((n + 1) * (n + 1))) ”
)


theorem proof_of_solver_partial_solve_wit_22_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_partial_solve_wit_22_pure := by
  change canonical_solver_partial_solve_wit_22_pure
  unfold canonical_solver_partial_solve_wit_22_pure
  right
  intro matrix_data queries_data raw_queries n matrix q queries out values row_l col_l result S cells i x1 y1 x2 y2 sum row col retval __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55
  subst S
  intro state hh
  exact H47.1.2.1

private noncomputable def canonical_solver_partial_solve_wit_23_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < q)) (PreH14 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH15 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH16 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH17 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH18 : (1 <= x1)) (PreH19 : (x1 <= x2)) (PreH20 : (x2 < S)) (PreH21 : (1 <= y1)) (PreH22 : (y1 <= y2)) (PreH23 : (y2 < S)) (PreH24 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH25 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH26 : (RectanglesBounded row_l S 4002000000000000)) (PreH27 : (RectanglesBounded col_l S 4002000000000000)) (PreH28 : (RectIntermediatesSafe sum_l S)) (PreH29 : (RectIntermediatesSafe row_l S)) (PreH30 : (RectIntermediatesSafe col_l S)) (PreH31 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH32 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "sm" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (sum_l)) = ((n + 1) * (n + 1))) ” &&
  “ ((4 * (Z.pow (10) (12))) <= 4002000000000000) ” &&
  “ ((0 : Int) <= (4 * (Z.pow (10) (12)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (cells <= UINT_MAX)) (PreH2 : (cells >= (0 : Int))) (PreH3 : (y2 <= INT_MAX)) (PreH4 : (x2 <= INT_MAX)) (PreH5 : (y1 <= INT_MAX)) (PreH6 : (x1 <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (S <= INT_MAX)) (PreH9 : (q <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (y2 >= INT_MIN)) (PreH12 : (x2 >= INT_MIN)) (PreH13 : (y1 >= INT_MIN)) (PreH14 : (x1 >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (S >= INT_MIN)) (PreH17 : (q >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : (S = (n + 1))) (PreH20 : (cells = (S * S))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : (1 <= q)) (PreH24 : (q <= 1000000)) (PreH25 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH26 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH27 : (MatrixValuesBounded matrix_data n)) (PreH28 : (QueriesBounded queries_data n)) (PreH29 : (RawQueriesEncode queries_data raw_queries)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < q)) (PreH32 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH33 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH34 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH35 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH36 : (1 <= x1)) (PreH37 : (x1 <= x2)) (PreH38 : (x2 < S)) (PreH39 : (1 <= y1)) (PreH40 : (y1 <= y2)) (PreH41 : (y2 < S)) (PreH42 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH43 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH44 : (RectanglesBounded row_l S 4002000000000000)) (PreH45 : (RectanglesBounded col_l S 4002000000000000)) (PreH46 : (RectIntermediatesSafe sum_l S)) (PreH47 : (RectIntermediatesSafe row_l S)) (PreH48 : (RectIntermediatesSafe col_l S)) (PreH49 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH50 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "sm" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= (4 * (Z.pow (10) (12)))) ” &&
  “ ((4 * (Z.pow (10) (12))) <= 4002000000000000) ” &&
  “ (((@Zlength Int) (sum_l)) = ((n + 1) * (n + 1))) ”
)


theorem proof_of_solver_partial_solve_wit_23_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal.solver_partial_solve_wit_23_pure := by
  change canonical_solver_partial_solve_wit_23_pure
  unfold canonical_solver_partial_solve_wit_23_pure
  right
  intro matrix_data queries_data raw_queries n matrix q queries out sum_l row_l col_l result S cells i x1 y1 x2 y2 sum row col __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50
  subst S
  intro state hh
  exact ⟨by change (0:Int) ≤ 4*Z.pow 10 12;norm_num[Z.pow],by change 4*Z.pow 10 12 ≤ 4002000000000000;norm_num[Z.pow],H42.1.1⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_proof_manual
