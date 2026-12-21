import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_next_year_safety_wit_22 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”
)

theorem proof_of_next_year_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_22 := by
  change canonical_next_year_safety_wit_22
  unfold canonical_next_year_safety_wit_22
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2147483647) ∧ (((-2147483648)) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_23 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”
)

theorem proof_of_next_year_safety_wit_23 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_23 := by
  change canonical_next_year_safety_wit_23
  unfold canonical_next_year_safety_wit_23
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= 2147483647) ∧ (((-2147483648)) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_24 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”
)

theorem proof_of_next_year_safety_wit_24 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_24 := by
  change canonical_next_year_safety_wit_24
  unfold canonical_next_year_safety_wit_24
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= 2147483647) ∧ (((-2147483648)) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_25 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”
)

theorem proof_of_next_year_safety_wit_25 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_25 := by
  change canonical_next_year_safety_wit_25
  unfold canonical_next_year_safety_wit_25
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= 2147483647) ∧ (((-2147483648)) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_26 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”
)

theorem proof_of_next_year_safety_wit_26 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_26 := by
  change canonical_next_year_safety_wit_26
  unfold canonical_next_year_safety_wit_26
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= 2147483647) ∧ (((-2147483648)) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_27 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”
)

theorem proof_of_next_year_safety_wit_27 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_27 := by
  change canonical_next_year_safety_wit_27
  unfold canonical_next_year_safety_wit_27
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= 2147483647) ∧ (((-2147483648)) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_35 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ”
)

theorem proof_of_next_year_safety_wit_35 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_35 := by
  change canonical_next_year_safety_wit_35
  unfold canonical_next_year_safety_wit_35
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2147483647) ∧ (((-2147483648)) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_36 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) ”
)

theorem proof_of_next_year_safety_wit_36 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_36 := by
  change canonical_next_year_safety_wit_36
  unfold canonical_next_year_safety_wit_36
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) <= 2147483647) ∧ (((-2147483648)) <= ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10))) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_37 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) ”
)

theorem proof_of_next_year_safety_wit_37 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_37 := by
  change canonical_next_year_safety_wit_37
  unfold canonical_next_year_safety_wit_37
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : (((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10) <= 2147483647) ∧ (((-2147483648)) <= ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_38 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) ”
)

theorem proof_of_next_year_safety_wit_38 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_38 := by
  change canonical_next_year_safety_wit_38
  unfold canonical_next_year_safety_wit_38
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : ((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) <= 2147483647) ∧ (((-2147483648)) <= (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100))) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_39 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) ”
)

theorem proof_of_next_year_safety_wit_39 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_39 := by
  change canonical_next_year_safety_wit_39
  unfold canonical_next_year_safety_wit_39
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : (((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100) <= 2147483647) ∧ (((-2147483648)) <= ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_safety_wit_40 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v <= 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
  ** ((( &( "cand" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) ”
)

theorem proof_of_next_year_safety_wit_40 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_40 := by
  change canonical_next_year_safety_wit_40
  unfold canonical_next_year_safety_wit_40
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H9,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H15];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have h : (((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) <= 2147483647) ∧ (((-2147483648)) <= ((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000)) := by rw[hrep];omega
  exact h

private noncomputable def canonical_next_year_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((Z.quot y 1000) :: ((Z.rem (Z.quot y 100) 10) :: ((Z.rem (Z.quot y 10) 10) :: ((Z.rem y 10) :: (@List.nil Int))))))
|--
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 2011) ” &&
  “ (BestScanned y prev (0 : Int) (DigitLower ((0 : Int))) (-1)) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 (YearDigits (y)))
) ∨
(
forall (y : Int) (prev : Int) ,
forall (PreH1 : (1000 <= y)) (PreH2 : (y <= 9999)) (PreH3 : (1000 <= prev)) (PreH4 : (prev <= 2011)) ,
  TT && emp 
|--
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ (BestScanned y prev (0 : Int) (DigitLower ((0 : Int))) (-1)) ” &&
  “ (((Z.quot y 1000) :: ((Z.rem (Z.quot y 100) 10) :: ((Z.rem (Z.quot y 10) 10) :: ((Z.rem y 10) :: (@List.nil Int))))) = (YearDigits (y))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_1 := by
  change canonical_next_year_entail_wit_1
  unfold canonical_next_year_entail_wit_1
  right
  intro y prev H1 H2 H3 H4 state hh
  have hd:=digits_four y ⟨H1,H2⟩
  have hb0:0≤Znth 0 (YearDigits y) 0 ∧ Znth 0 (YearDigits y) 0≤9 := (Forall_Znth _ 0 _).mp hd.2.1 0 (by rw[hd.1];omega)
  have hb1:0≤Znth 1 (YearDigits y) 0 ∧ Znth 1 (YearDigits y) 0≤9 := (Forall_Znth _ 0 _).mp hd.2.1 1 (by rw[hd.1];omega)
  have hb2:0≤Znth 2 (YearDigits y) 0 ∧ Znth 2 (YearDigits y) 0≤9 := (Forall_Znth _ 0 _).mp hd.2.1 2 (by rw[hd.1];omega)
  have hb3:0≤Znth 3 (YearDigits y) 0 ∧ Znth 3 (YearDigits y) 0≤9 := (Forall_Znth _ 0 _).mp hd.2.1 3 (by rw[hd.1];omega)
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,scan_init y prev,quotient_digits y (by omega),hh.2⟩

private noncomputable def canonical_next_year_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos = (0 : Int))) (PreH2 : (pos < 4)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos <= 4)) (PreH9 : ((-1) <= best)) (PreH10 : (best <= 2011)) (PreH11 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH12 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH13 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH14 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH15 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH16 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH17 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH19 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 (YearDigits (y)))
|--
  (EX digits : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ ((Znth pos (YearDigits (y)) (0 : Int)) = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= 1) ” &&
  “ (1 <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos 1 best) ” &&
  “ (1 = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits))
  ||
  (EX digits : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ ((Znth pos (YearDigits (y)) (0 : Int)) = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= 1) ” &&
  “ (1 <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos 1 best) ” &&
  “ ((DigitLower (pos)) < 1) ” &&
  “ (digits = ((@replace_Znth Int) (pos) ((1 - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits))

theorem proof_of_next_year_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_2_1 := by
  change canonical_next_year_entail_wit_2_1
  unfold canonical_next_year_entail_wit_2_1
  intro y prev pos best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 state hh
  have he:DigitLower pos=1 := by unfold DigitLower;rw[if_pos H1]
  rw[he] at H11
  exact Or.inl ⟨YearDigits y,H3,H4,H5,H6,H7,H2,rfl,(show DigitLower pos≤1 by omega),(show (1:Nat)≤10 by omega),H9,H10,H11,he.symm,rfl,H12,H13,H14,H15,H16,H17,H18,H19,hh⟩

private noncomputable def canonical_next_year_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos ≠ (0 : Int))) (PreH2 : (pos < 4)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos <= 4)) (PreH9 : ((-1) <= best)) (PreH10 : (best <= 2011)) (PreH11 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH12 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH13 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH14 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH15 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH16 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH17 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH19 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 (YearDigits (y)))
|--
  (EX digits : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ ((Znth pos (YearDigits (y)) (0 : Int)) = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (0 : Int) best) ” &&
  “ ((0 : Int) = (DigitLower (pos))) ” &&
  “ (digits = (YearDigits (y))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits))
  ||
  (EX digits : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ ((Znth pos (YearDigits (y)) (0 : Int)) = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (0 : Int) best) ” &&
  “ ((DigitLower (pos)) < (0 : Int)) ” &&
  “ (digits = ((@replace_Znth Int) (pos) (((0 : Int) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits (0 : Int))) ” &&
  “ ((Znth 1 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits (0 : Int))) ” &&
  “ ((Znth 2 digits (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits (0 : Int))) ” &&
  “ ((Znth 3 digits (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits))

theorem proof_of_next_year_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_2_2 := by
  change canonical_next_year_entail_wit_2_2
  unfold canonical_next_year_entail_wit_2_2
  intro y prev pos best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 state hh
  have he:DigitLower pos=0 := by unfold DigitLower;rw[if_neg H1]
  rw[he] at H11
  exact Or.inl ⟨YearDigits y,H3,H4,H5,H6,H7,H2,rfl,(show DigitLower pos≤0 by omega),(show (0:Int)≤10 by omega),H9,H10,H11,he.symm,rfl,H12,H13,H14,H15,H16,H17,H18,H19,hh⟩

private noncomputable def canonical_next_year_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_1 := by
  change canonical_next_year_entail_wit_3_1
  unfold canonical_next_year_entail_wit_3_1
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H14,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H20]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1 H3 H4 H5
  have hl:LegalNext y prev (CandidateValue y pos v) := ⟨⟨by omega,by omega⟩,(by omega),candidate_one y pos v ⟨by omega,by omega⟩ hp hv⟩
  have hscan:=scan_accept y prev pos v best (CandidateValue y pos v) hp hv H18 rfl hl (Or.inr (by omega))
  have hnext:v+1-1=v := by omega
  simp only[hnext,H20,overwrite] at he ⊢
  rw[he]
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_2 := by
  change canonical_next_year_entail_wit_3_2
  unfold canonical_next_year_entail_wit_3_2
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H14,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H20];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1 H3 H4 H5
  have hl:LegalNext y prev (CandidateValue y pos v) := ⟨⟨by omega,by omega⟩,(by omega),candidate_one y pos v ⟨by omega,by omega⟩ hp hv⟩
  have hscan:=scan_accept y prev pos v best (CandidateValue y pos v) hp hv H18 rfl hl (Or.inr (by omega))
  have hnext:v+1-1=v := by omega
  simp only[hnext,H20,overwrite] at he ⊢
  rw[he]
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : ((DigitLower (pos)) < v)) (PreH19 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_3 := by
  change canonical_next_year_entail_wit_3_3
  unfold canonical_next_year_entail_wit_3_3
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H13,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H19];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H2 H3 H4
  have hl:LegalNext y prev (CandidateValue y pos v) := ⟨⟨by omega,by omega⟩,(by omega),candidate_one y pos v ⟨by omega,by omega⟩ hp hv⟩
  have hscan:=scan_accept y prev pos v best (CandidateValue y pos v) hp hv H17 rfl hl (Or.inl (by omega))
  have hnext:v+1-1=v := by omega
  simp only[hnext,H19,overwrite] at he ⊢
  rw[he]
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH5 : (v <= 9)) (PreH6 : (1000 <= y)) (PreH7 : (y <= 9999)) (PreH8 : (1000 <= prev)) (PreH9 : (prev <= 2011)) (PreH10 : ((0 : Int) <= pos)) (PreH11 : (pos < 4)) (PreH12 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH13 : ((DigitLower (pos)) <= v)) (PreH14 : (v <= 10)) (PreH15 : ((-1) <= best)) (PreH16 : (best <= 2011)) (PreH17 : (BestScanned y prev pos v best)) (PreH18 : (v = (DigitLower (pos)))) (PreH19 : (digits = (YearDigits (y)))) (PreH20 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH21 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH23 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH25 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH26 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH27 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) (((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)))) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_4 := by
  change canonical_next_year_entail_wit_3_4
  unfold canonical_next_year_entail_wit_3_4
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H13,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H19]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H2 H3 H4
  have hl:LegalNext y prev (CandidateValue y pos v) := ⟨⟨by omega,by omega⟩,(by omega),candidate_one y pos v ⟨by omega,by omega⟩ hp hv⟩
  have hscan:=scan_accept y prev pos v best (CandidateValue y pos v) hp hv H17 rfl hl (Or.inl (by omega))
  have hnext:v+1-1=v := by omega
  simp only[hnext,H19,overwrite] at he ⊢
  rw[he]
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : ((DigitLower (pos)) < v)) (PreH18 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_5 := by
  change canonical_next_year_entail_wit_3_5
  unfold canonical_next_year_entail_wit_3_5
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H12,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H18];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1 H2 H3
  have hr:¬LegalNext y prev (CandidateValue y pos v) ∨ (best≠ -1 ∧ best≤CandidateValue y pos v) := by
    left;intro hl;have hb:=hl.1;have hp:=hl.2.1;omega
  have hscan:=scan_reject y prev pos v best (CandidateValue y pos v) hp hv H16 rfl hr
  have hnext:v+1-1=v := by omega
  simp only[hnext,H18,overwrite] at he ⊢
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < prev)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH4 : (v <= 9)) (PreH5 : (1000 <= y)) (PreH6 : (y <= 9999)) (PreH7 : (1000 <= prev)) (PreH8 : (prev <= 2011)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < 4)) (PreH11 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH12 : ((DigitLower (pos)) <= v)) (PreH13 : (v <= 10)) (PreH14 : ((-1) <= best)) (PreH15 : (best <= 2011)) (PreH16 : (BestScanned y prev pos v best)) (PreH17 : (v = (DigitLower (pos)))) (PreH18 : (digits = (YearDigits (y)))) (PreH19 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH20 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH22 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH24 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH26 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_6 := by
  change canonical_next_year_entail_wit_3_6
  unfold canonical_next_year_entail_wit_3_6
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H12,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H18]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1 H2 H3
  have hr:¬LegalNext y prev (CandidateValue y pos v) ∨ (best≠ -1 ∧ best≤CandidateValue y pos v) := by
    left;intro hl;have hb:=hl.1;have hp:=hl.2.1;omega
  have hscan:=scan_reject y prev pos v best (CandidateValue y pos v) hp hv H16 rfl hr
  have hnext:v+1-1=v := by omega
  simp only[hnext,H18,overwrite] at he ⊢
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : ((DigitLower (pos)) < v)) (PreH16 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_7 := by
  change canonical_next_year_entail_wit_3_7
  unfold canonical_next_year_entail_wit_3_7
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H10,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H16];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1
  have hr:¬LegalNext y prev (CandidateValue y pos v) ∨ (best≠ -1 ∧ best≤CandidateValue y pos v) := by
    left;intro hl;have hb:=hl.1;have hp:=hl.2.1;omega
  have hscan:=scan_reject y prev pos v best (CandidateValue y pos v) hp hv H14 rfl hr
  have hnext:v+1-1=v := by omega
  simp only[hnext,H16,overwrite] at he ⊢
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) < 1000)) (PreH2 : (v <= 9)) (PreH3 : (1000 <= y)) (PreH4 : (y <= 9999)) (PreH5 : (1000 <= prev)) (PreH6 : (prev <= 2011)) (PreH7 : ((0 : Int) <= pos)) (PreH8 : (pos < 4)) (PreH9 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH10 : ((DigitLower (pos)) <= v)) (PreH11 : (v <= 10)) (PreH12 : ((-1) <= best)) (PreH13 : (best <= 2011)) (PreH14 : (BestScanned y prev pos v best)) (PreH15 : (v = (DigitLower (pos)))) (PreH16 : (digits = (YearDigits (y)))) (PreH17 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH18 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH19 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH20 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH21 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH22 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH24 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_8 := by
  change canonical_next_year_entail_wit_3_8
  unfold canonical_next_year_entail_wit_3_8
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H10,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H16]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1
  have hr:¬LegalNext y prev (CandidateValue y pos v) ∨ (best≠ -1 ∧ best≤CandidateValue y pos v) := by
    left;intro hl;have hb:=hl.1;have hp:=hl.2.1;omega
  have hscan:=scan_reject y prev pos v best (CandidateValue y pos v) hp hv H14 rfl hr
  have hnext:v+1-1=v := by omega
  simp only[hnext,H16,overwrite] at he ⊢
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : (v = (DigitLower (pos)))) (PreH17 : (digits = (YearDigits (y)))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_9 := by
  change canonical_next_year_entail_wit_3_9
  unfold canonical_next_year_entail_wit_3_9
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H11,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H17]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1 H2
  have hr:¬LegalNext y prev (CandidateValue y pos v) ∨ (best≠ -1 ∧ best≤CandidateValue y pos v) := by
    left;intro hl;have hb:=hl.1;have hp:=hl.2.1;omega
  have hscan:=scan_reject y prev pos v best (CandidateValue y pos v) hp hv H15 rfl hr
  have hnext:v+1-1=v := by omega
  simp only[hnext,H17,overwrite] at he ⊢
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) > 2011)) (PreH2 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH3 : (v <= 9)) (PreH4 : (1000 <= y)) (PreH5 : (y <= 9999)) (PreH6 : (1000 <= prev)) (PreH7 : (prev <= 2011)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < 4)) (PreH10 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH11 : ((DigitLower (pos)) <= v)) (PreH12 : (v <= 10)) (PreH13 : ((-1) <= best)) (PreH14 : (best <= 2011)) (PreH15 : (BestScanned y prev pos v best)) (PreH16 : ((DigitLower (pos)) < v)) (PreH17 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH18 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH19 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH21 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH23 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH24 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH25 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_10 := by
  change canonical_next_year_entail_wit_3_10
  unfold canonical_next_year_entail_wit_3_10
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H11,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H17];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1 H2
  have hr:¬LegalNext y prev (CandidateValue y pos v) ∨ (best≠ -1 ∧ best≤CandidateValue y pos v) := by
    left;intro hl;have hb:=hl.1;have hp:=hl.2.1;omega
  have hscan:=scan_reject y prev pos v best (CandidateValue y pos v) hp hv H15 rfl hr
  have hnext:v+1-1=v := by omega
  simp only[hnext,H17,overwrite] at he ⊢
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : (v = (DigitLower (pos)))) (PreH20 : (digits = (YearDigits (y)))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits)) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) (digits))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_11 := by
  change canonical_next_year_entail_wit_3_11
  unfold canonical_next_year_entail_wit_3_11
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H14,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H20]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1 H3 H4 H5
  have hr:¬LegalNext y prev (CandidateValue y pos v) ∨ (best≠ -1 ∧ best≤CandidateValue y pos v) := by
    right;constructor <;> omega
  have hscan:=scan_reject y prev pos v best (CandidateValue y pos v) hp hv H18 rfl hr
  have hnext:v+1-1=v := by omega
  simp only[hnext,H20,overwrite] at he ⊢
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_3_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (v) (digits)))
|--
  EX digits_2 : (List Int),
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < 4) ” &&
  “ (old = (Znth pos (YearDigits (y)) (0 : Int))) ” &&
  “ ((DigitLower (pos)) <= (v + 1)) ” &&
  “ ((v + 1) <= 10) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ ((DigitLower (pos)) < (v + 1)) ” &&
  “ (digits_2 = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) digits_2 (0 : Int))) ” &&
  “ ((Znth (0 : Int) digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 digits_2 (0 : Int))) ” &&
  “ ((Znth 1 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 digits_2 (0 : Int))) ” &&
  “ ((Znth 2 digits_2 (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 digits_2 (0 : Int))) ” &&
  “ ((Znth 3 digits_2 (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 digits_2)
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= prev)) (PreH4 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) <= 2011)) (PreH5 : ((((((Znth (0 : Int) ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 1000) + ((Znth 1 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 100)) + ((Znth 2 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int)) * 10)) + (Znth 3 ((@replace_Znth Int) (pos) (v) (digits)) (0 : Int))) >= 1000)) (PreH6 : (v <= 9)) (PreH7 : (1000 <= y)) (PreH8 : (y <= 9999)) (PreH9 : (1000 <= prev)) (PreH10 : (prev <= 2011)) (PreH11 : ((0 : Int) <= pos)) (PreH12 : (pos < 4)) (PreH13 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH14 : ((DigitLower (pos)) <= v)) (PreH15 : (v <= 10)) (PreH16 : ((-1) <= best)) (PreH17 : (best <= 2011)) (PreH18 : (BestScanned y prev pos v best)) (PreH19 : ((DigitLower (pos)) < v)) (PreH20 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH21 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH22 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH23 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH24 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH25 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH26 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH27 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH28 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ ((Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y)))) (0 : Int))) ” &&
  “ (BestScanned y prev pos (v + 1) best) ” &&
  “ (((@replace_Znth Int) (pos) (v) (digits)) = ((@replace_Znth Int) (pos) (((v + 1) - 1)) ((YearDigits (y))))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_3_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_3_12 := by
  change canonical_next_year_entail_wit_3_12
  unfold canonical_next_year_entail_wit_3_12
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 state hh
  have hp:0≤pos ∧ pos<4 := ⟨by omega,by omega⟩
  have hv:DigitLower pos≤v ∧ v≤9 := ⟨H14,by omega⟩
  have hrep:replace_Znth pos v digits=replace_Znth pos v (YearDigits y) := by rw[H20];rw[overwrite]
  have hc:=candidate_four y pos v ⟨by omega,by omega⟩ hp hv
  have hb0:0≤Znth 0 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 0 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 0 (by rw[hc.1];omega)
  have hb1:0≤Znth 1 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 1 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 1 (by rw[hc.1];omega)
  have hb2:0≤Znth 2 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 2 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 2 (by rw[hc.1];omega)
  have hb3:0≤Znth 3 (replace_Znth pos v (YearDigits y)) 0 ∧ Znth 3 (replace_Znth pos v (YearDigits y)) 0≤9 := (Forall_Znth _ 0 _).mp hc.2.1 3 (by rw[hc.1];omega)
  have he: Znth 0 (replace_Znth pos v digits) 0*1000+Znth 1 (replace_Znth pos v digits) 0*100+Znth 2 (replace_Znth pos v digits) 0*10+Znth 3 (replace_Znth pos v digits) 0=CandidateValue y pos v := by rw[hrep];unfold CandidateValue DigitsValue;omega
  rw[he] at H1 H3 H4 H5
  have hr:¬LegalNext y prev (CandidateValue y pos v) ∨ (best≠ -1 ∧ best≤CandidateValue y pos v) := by
    right;constructor <;> omega
  have hscan:=scan_reject y prev pos v best (CandidateValue y pos v) hp hv H18 rfl hr
  have hnext:v+1-1=v := by omega
  simp only[hnext,H20,overwrite] at he ⊢
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hscan,True.intro,hh.2⟩

private noncomputable def canonical_next_year_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (old) (digits)))
|--
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= (pos + 1)) ” &&
  “ ((pos + 1) <= 4) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 (YearDigits (y)))
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : (v = (DigitLower (pos)))) (PreH15 : (digits = (YearDigits (y)))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best) ” &&
  “ (((@replace_Znth Int) (pos) (old) (digits)) = digits) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_4_1 := by
  change canonical_next_year_entail_wit_4_1
  unfold canonical_next_year_entail_wit_4_1
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hb:=lower_bounds pos
  exact False.elim (by omega)

private noncomputable def canonical_next_year_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 ((@replace_Znth Int) (pos) (old) (digits)))
|--
  “ (1000 <= y) ” &&
  “ (y <= 9999) ” &&
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ” &&
  “ ((0 : Int) <= (pos + 1)) ” &&
  “ ((pos + 1) <= 4) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 2011) ” &&
  “ (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ”
  &&  (naive_C_Rules.IntArray.full ( &( "d" ) ) 4 (YearDigits (y)))
) ∨
(
forall (y : Int) (prev : Int) (digits : (List Int)) (pos : Int) (old : Int) (v : Int) (best : Int) ,
forall (PreH1 : (v > 9)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < 4)) (PreH8 : (old = (Znth pos (YearDigits (y)) (0 : Int)))) (PreH9 : ((DigitLower (pos)) <= v)) (PreH10 : (v <= 10)) (PreH11 : ((-1) <= best)) (PreH12 : (best <= 2011)) (PreH13 : (BestScanned y prev pos v best)) (PreH14 : ((DigitLower (pos)) < v)) (PreH15 : (digits = ((@replace_Znth Int) (pos) ((v - 1)) ((YearDigits (y)))))) (PreH16 : ((0 : Int) <= (Znth (0 : Int) digits (0 : Int)))) (PreH17 : ((Znth (0 : Int) digits (0 : Int)) <= 9)) (PreH18 : ((0 : Int) <= (Znth 1 digits (0 : Int)))) (PreH19 : ((Znth 1 digits (0 : Int)) <= 9)) (PreH20 : ((0 : Int) <= (Znth 2 digits (0 : Int)))) (PreH21 : ((Znth 2 digits (0 : Int)) <= 9)) (PreH22 : ((0 : Int) <= (Znth 3 digits (0 : Int)))) (PreH23 : ((Znth 3 digits (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int))) ” &&
  “ ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int))) ” &&
  “ (BestScanned y prev (pos + 1) (DigitLower ((pos + 1))) best) ” &&
  “ (((@replace_Znth Int) (pos) (old) (digits)) = (YearDigits (y))) ”
  &&  emp
)

theorem proof_of_next_year_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_entail_wit_4_2 := by
  change canonical_next_year_entail_wit_4_2
  unfold canonical_next_year_entail_wit_4_2
  right
  intro y prev digits pos old v best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 state hh
  have hd:=digits_four y ⟨H2,H3⟩
  have hb0:0≤Znth 0 (YearDigits y) 0 ∧ Znth 0 (YearDigits y) 0≤9 := (Forall_Znth _ 0 _).mp hd.2.1 0 (by rw[hd.1];omega)
  have hb1:0≤Znth 1 (YearDigits y) 0 ∧ Znth 1 (YearDigits y) 0≤9 := (Forall_Znth _ 0 _).mp hd.2.1 1 (by rw[hd.1];omega)
  have hb2:0≤Znth 2 (YearDigits y) 0 ∧ Znth 2 (YearDigits y) 0≤9 := (Forall_Znth _ 0 _).mp hd.2.1 2 (by rw[hd.1];omega)
  have hb3:0≤Znth 3 (YearDigits y) 0 ∧ Znth 3 (YearDigits y) 0≤9 := (Forall_Znth _ 0 _).mp hd.2.1 3 (by rw[hd.1];omega)
  have he:v=10 := by omega
  rw[he] at H13
  have hs:=scan_finished y prev pos best ⟨H6,H7⟩ H13
  have hr:replace_Znth pos old digits=YearDigits y := by rw[H15,H8,restore]
  exact ⟨hb3.2,hb3.1,hb2.2,hb2.1,hb1.2,hb1.1,hb0.2,hb0.1,hs,hr,hh.2⟩

private noncomputable def canonical_next_year_return_wit_1 : Prop :=
(
forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos >= 4)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= 4)) (PreH8 : ((-1) <= best)) (PreH9 : (best <= 2011)) (PreH10 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH11 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH12 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH13 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH14 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH15 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH16 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH18 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ (NextYearResult y prev best) ”
  &&  emp
) ∨
(
forall (y : Int) (prev : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos >= 4)) (PreH2 : (1000 <= y)) (PreH3 : (y <= 9999)) (PreH4 : (1000 <= prev)) (PreH5 : (prev <= 2011)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= 4)) (PreH8 : ((-1) <= best)) (PreH9 : (best <= 2011)) (PreH10 : (BestScanned y prev pos (DigitLower (pos)) best)) (PreH11 : ((0 : Int) <= (Znth (0 : Int) (YearDigits (y)) (0 : Int)))) (PreH12 : ((Znth (0 : Int) (YearDigits (y)) (0 : Int)) <= 9)) (PreH13 : ((0 : Int) <= (Znth 1 (YearDigits (y)) (0 : Int)))) (PreH14 : ((Znth 1 (YearDigits (y)) (0 : Int)) <= 9)) (PreH15 : ((0 : Int) <= (Znth 2 (YearDigits (y)) (0 : Int)))) (PreH16 : ((Znth 2 (YearDigits (y)) (0 : Int)) <= 9)) (PreH17 : ((0 : Int) <= (Znth 3 (YearDigits (y)) (0 : Int)))) (PreH18 : ((Znth 3 (YearDigits (y)) (0 : Int)) <= 9)) ,
  TT && emp 
|--
  “ (NextYearResult y prev best) ”
  &&  emp
)

theorem proof_of_next_year_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_return_wit_1 := by
  change canonical_next_year_return_wit_1
  unfold canonical_next_year_return_wit_1
  right
  intro y prev pos best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have he:pos=4 := by omega
  rw[he] at H10
  exact ⟨scan_complete y prev best H10,hh.2⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  (naive_C_Rules.IntArray.full years n input_years)
  ** (naive_C_Rules.IntArray.full_shape out n)
|--
  EX done : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = ((@Zlength Int) (done))) ” &&
  “ (1000 = (PreviousYear (done))) ” &&
  “ (GreedyPrefix input_years done) ”
  &&  (naive_C_Rules.IntArray.full years n input_years)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) (0 : Int) done)
  ** (naive_C_Rules.IntArray.seg_shape out (0 : Int) n)
) ∨
(
forall (input_years : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1000 <= (Znth i input_years (0 : Int))) ∧ ((Znth i input_years (0 : Int)) <= 9999)))) (PreH4 : (n = ((@Zlength Int) (input_years)))) ,
  (naive_C_Rules.IntArray.full_shape out n)
|--
  “ (GreedyPrefix input_years (@List.nil Int)) ” &&
  “ (1000 = (PreviousYear ((@List.nil Int)))) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  (naive_C_Rules.IntArray.seg_shape out (0 : Int) n)
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro input_years n out H1 H2 H3 H4 state hh
  exact ⟨greedy_empty input_years,rfl,rfl,naive_C_Rules.IntArray.full_shape_to_seg_shape out n state hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.full years n input_years)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) i done)
  ** (naive_C_Rules.IntArray.seg_shape out i n)
|--
  EX done_2 : (List Int), EX old_out : Int,
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i = ((@Zlength Int) (done_2))) ” &&
  “ (prev = (PreviousYear (done_2))) ” &&
  “ (GreedyPrefix input_years done_2) ”
  &&  (naive_C_Rules.IntArray.full years n input_years)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) i done_2)
  ** (((out + (i * sizeof(INT)))) # Int |-> (old_out))
  ** (naive_C_Rules.IntArray.missing_i_shape out i i n)
) ∨
(
forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.seg_shape out (i + 1) n)
|--
  (naive_C_Rules.IntArray.missing_i_shape out i i n)
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro input_years n out done i prev H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  rel_rw [naive_C_Rules.IntArray.missing_i_shape_unfold out i i n H1]
  Left
  entailer!

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (naive_C_Rules.IntArray.full years n input_years)
  ** (naive_C_Rules.IntArray.missing_i_shape out i i n)
|--
  EX done_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((i + 1) = ((@Zlength Int) (done_2))) ” &&
  “ ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) = (PreviousYear (done_2))) ” &&
  “ (GreedyPrefix input_years done_2) ”
  &&  (naive_C_Rules.IntArray.full years n input_years)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) done_2)
  ** (naive_C_Rules.IntArray.seg_shape out (i + 1) n)
) ∨
(
forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) >= (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (naive_C_Rules.IntArray.missing_i_shape out i i n)
|--
  EX done_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (input_years))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((i + 1) = ((@Zlength Int) (done_2))) ” &&
  “ ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) = (PreviousYear (done_2))) ” &&
  “ (GreedyPrefix input_years done_2) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) done_2)
  ** (naive_C_Rules.IntArray.seg_shape out (i + 1) n)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro input_years n out done old_out i prev retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have hi:0≤i ∧ i<Zlength (done++[old_out]) := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
  rw[Znth_replace_Znth_Same 0 _ i retval hi] at H1
  have hn:MinimalNext (Znth i input_years 0) prev retval := by
    rcases H2 with ⟨he,_⟩|hn
    · omega
    · exact hn
  have hnew:=greedy_snoc input_years done retval (by omega) H11 (by rw[←H9,←H10];exact hn)
  have hrepl:replace_Znth i retval (done++[old_out])=done++[retval] := by rw[H9,replace_snoc]
  have hlen:Zlength (done++[retval])=i+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
  have hprev:Znth i (replace_Znth i retval (done++[old_out])) 0=PreviousYear (done++[retval]) := by rw[Znth_replace_Znth_Same 0 _ i retval hi,previous_snoc]
  rw[hrepl]
  sep_apply (naive_C_Rules.IntArray.missing_i_shape_to_seg_shape_head out i n H8)
  Exists (done++[retval])
  entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.full years n input_years)
  ** (naive_C_Rules.IntArray.seg out (0 : Int) i done)
  ** (naive_C_Rules.IntArray.seg_shape out i n)
|--
  EX result : (List Int),
  “ (1 = 1) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years ((@Option.some (List Int)) (result))) ”
  &&  (naive_C_Rules.IntArray.full out n result)
  ** (naive_C_Rules.IntArray.full years n input_years)
) ∨
(
forall (input_years : (List Int)) (n : Int) (done : (List Int)) (i : Int) (prev : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (input_years)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i = ((@Zlength Int) (done)))) (PreH9 : (prev = (PreviousYear (done)))) (PreH10 : (GreedyPrefix input_years done)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years ((@Option.some (List Int)) (done))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro input_years n done i prev H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  have hs:Spec input_years (some done) := Or.inr ⟨done,rfl,greedy_valid input_years done H10 (by omega)⟩
  exact ⟨hs,hh.2⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (naive_C_Rules.IntArray.full years n input_years)
  ** (naive_C_Rules.IntArray.missing_i_shape out i i n)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years (@Option.none (List Int))) ”
  &&  (naive_C_Rules.IntArray.full_shape out n)
  ** (naive_C_Rules.IntArray.full years n input_years)
) ∨
(
forall (input_years : (List Int)) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) (retval : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))) (0 : Int)) < (0 : Int))) (PreH2 : (NextYearResult (Znth i input_years (0 : Int)) prev retval)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (input_years)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i = ((@Zlength Int) (done)))) (PreH10 : (prev = (PreviousYear (done)))) (PreH11 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((done ++ (old_out :: (@List.nil Int))))))
  ** (naive_C_Rules.IntArray.missing_i_shape out i i n)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_lib.Spec  input_years (@Option.none (List Int))) ”
  &&  (naive_C_Rules.IntArray.full_shape out n)
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  right
  intro input_years n out done old_out i prev retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have hi:0≤i ∧ i<Zlength (done++[old_out]) := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
  rw[Znth_replace_Znth_Same 0 _ i retval hi] at H1
  have hn:∀ cand,¬LegalNext (Znth i input_years 0) prev cand := by
    rcases H2 with ⟨_,hn⟩|hn
    · exact hn
    · have hb:=hn.1.1;omega
  have hs:Spec input_years none := Or.inl ⟨rfl,greedy_impossible input_years done H11 (by omega) (by rw[←H9,←H10];exact hn)⟩
  sep_apply (naive_C_Rules.IntArray.missing_i_shape_to_seg_shape_head out i n H8)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape out (i+1) (replace_Znth i retval (done++[old_out])))
  sep_apply (naive_C_Rules.IntArray.full_shape_to_seg_shape out (i+1))
  have hm:=naive_C_Rules.IntArray.seg_shape_merge_to_full_shape out 0 (i+1) n (by omega)
  simp only[Int.zero_mul,Int.add_zero,Int.sub_zero] at hm
  sep_apply hm
  entailer!

private noncomputable def canonical_solver_partial_solve_wit_2_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (input_years)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (i = ((@Zlength Int) (done)))) (PreH8 : (prev = (PreviousYear (done)))) (PreH9 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (naive_C_Rules.IntArray.missing_i_shape out i i n)
|--
  “ (prev <= 2011) ” &&
  “ (1000 <= prev) ”
) ∨
(
forall (input_years : (List Int)) (years : Int) (n : Int) (out : Int) (done : (List Int)) (old_out : Int) (i : Int) (prev : Int) ,
forall (PreH1 : (prev <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (prev >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (n = ((@Zlength Int) (input_years)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1000 <= (Znth k input_years (0 : Int))) ∧ ((Znth k input_years (0 : Int)) <= 9999)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (i = ((@Zlength Int) (done)))) (PreH14 : (prev = (PreviousYear (done)))) (PreH15 : (GreedyPrefix input_years done)) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) (done ++ (old_out :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full years n input_years)
  ** ((( &( "years" ) )) # Ptr |-> (years))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** (naive_C_Rules.IntArray.missing_i_shape out i i n)
|--
  “ (1000 <= prev) ” &&
  “ (prev <= 2011) ”
)

theorem proof_of_solver_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.solver_partial_solve_wit_2_pure := by
  change canonical_solver_partial_solve_wit_2_pure
  unfold canonical_solver_partial_solve_wit_2_pure
  right
  intro input_years years n out done old_out i prev H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hb:=previous_bounds input_years done H15
  rw[←H14] at hb
  exact hb

theorem proof_of_next_year_safety_wit_68 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_68 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_68
  intro y prev digits pos old v best _ hv _ _ _ _ _ _ _ hl
  intros
  intro state hh
  have hp := (lower_bounds pos).1
  exact ⟨(show v + 1 ≤ 2147483647 by omega), (show -2147483648 ≤ v + 1 by omega)⟩

theorem proof_of_next_year_safety_wit_70 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_70 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_70
  intro y prev digits pos old v best _ _ hv _ _ _ _ _ _ _ hl
  intros
  intro state hh
  have hp := (lower_bounds pos).1
  exact ⟨(show v + 1 ≤ 2147483647 by omega), (show -2147483648 ≤ v + 1 by omega)⟩

theorem proof_of_next_year_safety_wit_72 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_72 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_72
  intro y prev digits pos old v best _ _ hv _ _ _ _ _ _ _ hl
  intros
  intro state hh
  have hp := (lower_bounds pos).1
  exact ⟨(show v + 1 ≤ 2147483647 by omega), (show -2147483648 ≤ v + 1 by omega)⟩

theorem proof_of_next_year_safety_wit_74 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_74 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_74
  intro y prev digits pos old v best _ _ _ _ _ hv _ _ _ _ _ _ _ hl
  intros
  intro state hh
  have hp := (lower_bounds pos).1
  exact ⟨(show v + 1 ≤ 2147483647 by omega), (show -2147483648 ≤ v + 1 by omega)⟩

theorem proof_of_next_year_safety_wit_76 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_76 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_goal.next_year_safety_wit_76
  intro y prev digits pos old v best _ _ _ _ _ hv _ _ _ _ _ _ _ hl
  intros
  intro state hh
  have hp := (lower_bounds pos).1
  exact ⟨(show v + 1 ≤ 2147483647 by omega), (show -2147483648 ≤ v + 1 by omega)⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P056_65B_harry_potter_and_the_history_of_magic_proof_manual
