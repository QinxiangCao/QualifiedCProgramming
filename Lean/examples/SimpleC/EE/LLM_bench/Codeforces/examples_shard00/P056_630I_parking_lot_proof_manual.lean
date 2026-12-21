import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

private noncomputable def canonical_power4_safety_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((r * 4) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (r * 4)) ”
) ∨
(
forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((r * 4) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (r * 4)) ”
)

theorem proof_of_power4_safety_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.power4_safety_wit_5 := by
  change canonical_power4_safety_wit_5
  unfold canonical_power4_safety_wit_5
  left
  intro e e_2 r H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  have hb:=H8 (by omega)
  norm_num only[Z.pow] at hb
  have hp0 : ((r * 4) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp1 : ((-9223372036854775808) <= (r * 4)) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_power4_entail_wit_1 : Prop :=
forall (e : Int) ,
forall (PreH1 : ((-1) <= e)) (PreH2 : (e <= 27)) ,
  TT && emp 
|--
  (“ (e = (-1)) ” &&
  “ (e = (-1)) ” &&
  “ (1 = 1) ”
  &&  emp)
  ||
  (“ ((0 : Int) <= e) ” &&
  “ (e <= e) ” &&
  “ (e <= 27) ” &&
  “ (1 = (Z.pow (4) ((e - e)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (Z.pow (4) (27))) ” &&
  “ (((0 : Int) < e) -> (1 <= (Z.pow (4) (26)))) ”
  &&  emp)

theorem proof_of_power4_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.power4_entail_wit_1 := by
  change canonical_power4_entail_wit_1
  unfold canonical_power4_entail_wit_1
  intro e H1 H2
  intro state hh
  by_cases he:e=(-1)
  · left;exact ⟨he,he,rfl,hh.2⟩
  · right
    have h0:0≤e:=by omega
    have hp:(1:Int)=Z.pow 4 (e-e):=by norm_num only[Int.sub_self,Z.pow,pow_zero]
    have h27:(1:Int)≤Z.pow 4 27:=by norm_num only[Z.pow]
    have h26:0<e → (1:Int)≤Z.pow 4 26:=by intro _;norm_num only[Z.pow]
    exact ⟨h0,le_refl _,H2,hp,le_refl _,h27,h26,hh.2⟩

private noncomputable def canonical_power4_entail_wit_2 : Prop :=
(
forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  TT && emp 
|--
  “ ((0 : Int) <= (e_2 - 1)) ” &&
  “ ((e_2 - 1) <= e) ” &&
  “ (e <= 27) ” &&
  “ ((r * 4) = (Z.pow (4) ((e - (e_2 - 1))))) ” &&
  “ (1 <= (r * 4)) ” &&
  “ ((r * 4) <= (Z.pow (4) (27))) ” &&
  “ (((0 : Int) < (e_2 - 1)) -> ((r * 4) <= (Z.pow (4) (26)))) ”
  &&  emp
) ∨
(
forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  TT && emp 
|--
  “ (((0 : Int) < (e_2 - 1)) -> ((r * 4) <= (Z.pow (4) (26)))) ” &&
  “ ((r * 4) <= (Z.pow (4) (27))) ” &&
  “ ((r * 4) = (Z.pow (4) ((e - (e_2 - 1))))) ”
  &&  emp
)

theorem proof_of_power4_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.power4_entail_wit_2 := by
  change canonical_power4_entail_wit_2
  unfold canonical_power4_entail_wit_2
  left
  intro e e_2 r H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  have he:e-(e_2-1)=(e-e_2)+1:=by omega
  have hr:r*4=Z.pow 4 (e-(e_2-1)):=by rw[he,pow_step (e-e_2) (by omega),←H5]
  have hb:=pow_bounds (e-(e_2-1)) 27 (by omega)
  have hp:1≤r*4:=by rw[hr];exact hb.1
  have hmax:r*4≤Z.pow 4 27:=by rw[hr];exact hb.2
  have hnext:0<e_2-1 → r*4≤Z.pow 4 26:=by
    intro hh
    rw[hr]
    exact (pow_bounds (e-(e_2-1)) 26 (by omega)).2
  have hp0 : ((0 : Int) <= (e_2 - 1)) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp1 : ((e_2 - 1) <= e) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp2 : (e <= 27) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp3 : ((r * 4) = (Z.pow (4) ((e - (e_2 - 1))))) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp4 : (1 <= (r * 4)) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp5 : ((r * 4) <= (Z.pow (4) (27))) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp6 : (((0 : Int) < (e_2 - 1)) -> ((r * 4) <= (Z.pow (4) (26)))) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hh.2⟩

private noncomputable def canonical_power4_return_wit_2 : Prop :=
(
forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  TT && emp 
|--
  “ ((0 : Int) <= e) ” &&
  “ (r = (Z.pow (4) (e))) ”
  &&  emp
) ∨
(
forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  TT && emp 
|--
  “ (r = (Z.pow (4) (e))) ”
  &&  emp
)

theorem proof_of_power4_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.power4_return_wit_2 := by
  change canonical_power4_return_wit_2
  unfold canonical_power4_return_wit_2
  left
  intro e e_2 r H1 H2 H3 H4 H5 H6 H7 H8
  intro state hh
  have he:e_2=0:=by omega
  have hr:r=Z.pow 4 e:=by simpa only[he,Int.sub_zero] using H5
  have hp0 : ((0 : Int) <= e) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp1 : (r = (Z.pow (4) (e))) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hp1,hh.2⟩

private noncomputable def canonical_solver_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((24 * retval) + (((n - 3) * 36) * retval_2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((24 * retval) + (((n - 3) * 36) * retval_2))) ”
) ∨
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((24 * retval) + (((n - 3) * 36) * retval_2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((24 * retval) + (((n - 3) * 36) * retval_2))) ”
)

theorem proof_of_solver_safety_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.solver_safety_wit_6 := by
  change canonical_solver_safety_wit_6
  unfold canonical_solver_safety_wit_6
  left
  intro n retval retval_2 H1 H2 H3 H4 H5 H6
  intro state hh
  have hn:n=3:=by omega
  have hf:retval=1:=by simpa only[hn,Int.sub_self,Z.pow,pow_zero] using H4
  have hz:(n-3)*36*retval_2=0:=by rw[hn];norm_num only[Int.sub_self,zero_mul]
  have hp0 : (((24 * retval) + (((n - 3) * 36) * retval_2)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp1 : ((-9223372036854775808) <= ((24 * retval) + (((n - 3) * 36) * retval_2))) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((24 * retval) + (((n - 3) * 36) * retval_2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((24 * retval) + (((n - 3) * 36) * retval_2))) ”
) ∨
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((24 * retval) + (((n - 3) * 36) * retval_2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((24 * retval) + (((n - 3) * 36) * retval_2))) ”
)

theorem proof_of_solver_safety_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.solver_safety_wit_7 := by
  change canonical_solver_safety_wit_7
  unfold canonical_solver_safety_wit_7
  left
  intro n retval retval_2 H1 H2 H3 H4 H5 H6
  intro state hh
  have hf:=pow_bounds (n-3) 27 (by omega)
  have hs:=pow_bounds (n-4) 26 (by omega)
  rw[←H4] at hf
  rw[←H2] at hs
  norm_num only[Z.pow] at hf hs
  have hc:0≤(n-3)*36 ∧ (n-3)*36≤972:=by omega
  have hp:0≤(n-3)*36*retval_2 ∧ (n-3)*36*retval_2≤972*((4:Int)^26):=by
    constructor
    · exact mul_nonneg hc.1 (by omega)
    · exact mul_le_mul hc.2 hs.2 (by omega) (by omega)
  norm_num only[] at hp
  have hp0 : (((24 * retval) + (((n - 3) * 36) * retval_2)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp1 : ((-9223372036854775808) <= ((24 * retval) + (((n - 3) * 36) * retval_2))) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((((n - 3) * 36) * retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((n - 3) * 36) * retval_2)) ”
) ∨
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((((n - 3) * 36) * retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((n - 3) * 36) * retval_2)) ”
)

theorem proof_of_solver_safety_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.solver_safety_wit_9 := by
  change canonical_solver_safety_wit_9
  unfold canonical_solver_safety_wit_9
  left
  intro n retval retval_2 H1 H2 H3 H4 H5 H6
  intro state hh
  have hf:=pow_bounds (n-3) 27 (by omega)
  have hs:=pow_bounds (n-4) 26 (by omega)
  rw[←H4] at hf
  rw[←H2] at hs
  norm_num only[Z.pow] at hf hs
  have hc:0≤(n-3)*36 ∧ (n-3)*36≤972:=by omega
  have hp:0≤(n-3)*36*retval_2 ∧ (n-3)*36*retval_2≤972*((4:Int)^26):=by
    constructor
    · exact mul_nonneg hc.1 (by omega)
    · exact mul_le_mul hc.2 hs.2 (by omega) (by omega)
  norm_num only[] at hp
  have hp0 : ((((n - 3) * 36) * retval_2) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp1 : ((-9223372036854775808) <= (((n - 3) * 36) * retval_2)) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((24 * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (24 * retval)) ”
) ∨
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((24 * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (24 * retval)) ”
)

theorem proof_of_solver_safety_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.solver_safety_wit_14 := by
  change canonical_solver_safety_wit_14
  unfold canonical_solver_safety_wit_14
  left
  intro n retval retval_2 H1 H2 H3 H4 H5 H6
  intro state hh
  have hn:n=3:=by omega
  have hf:retval=1:=by simpa only[hn,Int.sub_self,Z.pow,pow_zero] using H4
  have hz:(n-3)*36*retval_2=0:=by rw[hn];norm_num only[Int.sub_self,zero_mul]
  have hp0 : ((24 * retval) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp1 : ((-9223372036854775808) <= (24 * retval)) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((24 * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (24 * retval)) ”
) ∨
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((24 * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (24 * retval)) ”
)

theorem proof_of_solver_safety_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.solver_safety_wit_15 := by
  change canonical_solver_safety_wit_15
  unfold canonical_solver_safety_wit_15
  left
  intro n retval retval_2 H1 H2 H3 H4 H5 H6
  intro state hh
  have hf:=pow_bounds (n-3) 27 (by omega)
  have hs:=pow_bounds (n-4) 26 (by omega)
  rw[←H4] at hf
  rw[←H2] at hs
  norm_num only[Z.pow] at hf hs
  have hc:0≤(n-3)*36 ∧ (n-3)*36≤972:=by omega
  have hp:0≤(n-3)*36*retval_2 ∧ (n-3)*36*retval_2≤972*((4:Int)^26):=by
    constructor
    · exact mul_nonneg hc.1 (by omega)
    · exact mul_le_mul hc.2 hs.2 (by omega) (by omega)
  norm_num only[] at hp
  have hp0 : ((24 * retval) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  have hp1 : ((-9223372036854775808) <= (24 * retval)) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.Spec  n ((24 * retval) + (((n - 3) * 36) * retval_2))) ”
  &&  emp
) ∨
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.Spec  n ((24 * retval) + (((n - 3) * 36) * retval_2))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  left
  intro n retval retval_2 H1 H2 H3 H4 H5 H6
  intro state hh
  have hp:Spec n (24*retval+(n-3)*36*retval_2):=by
    rw[H4,H2]
    exact closed_form_c n (by omega)
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.Spec  n ((24 * retval) + (((n - 3) * 36) * retval_2))) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hh.2⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.Spec  n ((24 * retval) + (((n - 3) * 36) * retval_2))) ”
  &&  emp
) ∨
(
forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.Spec  n ((24 * retval) + (((n - 3) * 36) * 1))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  left
  intro n retval retval_2 H1 H2 H3 H4 H5 H6
  intro state hh
  have hn:n=3:=by omega
  have hf:retval=1:=by simpa only[hn,Int.sub_self,Z.pow,pow_zero] using H4
  have hp:Spec n (24*retval+(n-3)*36*retval_2):=by
    rw[hn,hf]
    norm_num only[Int.sub_self,zero_mul,mul_one,add_zero]
    exact closed_form_three
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.Spec  n ((24 * retval) + (((n - 3) * 36) * retval_2))) := by
    first | assumption | rfl | omega | (solve | norm_num only[Int.sub_zero,Int.sub_self,Z.pow,pow_zero];omega)
  exact ⟨hp0,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_proof_manual
