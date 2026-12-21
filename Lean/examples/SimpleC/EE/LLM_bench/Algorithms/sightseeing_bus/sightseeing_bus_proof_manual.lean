import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_zero
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_certificate
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_travel
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_simulation_bounds
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_progress_bounds
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_repair_model
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_choice
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_inputs
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_scan
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_simulation
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_aggregation_step
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_proof_auto
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_arrays
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_aggregation
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SumLib SightseeingBus SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_solve_safety_wit_7 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_7
  left
  intro dist times origins destinations n m k d t a b latest counts i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full a m origins)
  ** ((( &( "x" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i origins (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i origins (0 : Int)) - 1)) ”
  have hp16:=(Forall_Znth _ 0 origins).mp PreH16 (i) (by omega)
  have hp17:=(Forall_Znth _ 0 destinations).mp PreH17 (i) (by omega)
  have hp:=forall2_Znth (·<·) PreH18 i (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_9 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_9
  left
  intro dist times origins destinations n m k d t a b latest counts i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full b m destinations)
  ** ((( &( "y" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** ((( &( "x" ) )) # Int |-> (((Znth i origins (0 : Int)) - 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i destinations (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i destinations (0 : Int)) - 1)) ”
  have hp16:=(Forall_Znth _ 0 origins).mp PreH16 (i) (by omega)
  have hp17:=(Forall_Znth _ 0 destinations).mp PreH17 (i) (by omega)
  have hp:=forall2_Znth (·<·) PreH18 i (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_11 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_11
  left
  intro dist times origins destinations n m k d t a b latest counts i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (naive_C_Rules.IntArray.full t m times)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) ”
  have hp36:=(Forall_Znth _ 0 counts).mp PreH36 (Znth i destinations 0-1) (by omega)
  have hp37:=(Forall_Znth _ 0 counts).mp PreH37 (Znth i destinations 0-1) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_13 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_13
  left
  intro dist times origins destinations n m k d t a b latest counts i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) ”
  have hp36:=(Forall_Znth _ 0 counts).mp PreH36 (Znth i destinations 0-1) (by omega)
  have hp37:=(Forall_Znth _ 0 counts).mp PreH37 (Znth i destinations 0-1) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_25 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_25 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_25
  left
  intro dist times origins destinations n m k d t a b latest counts arrivals_prefix i cur PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> ((Znth i latest (0 : Int))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))) ”
  have hlen:=PreH26.1.1
  have hp27:=(Forall_Znth _ 0 latest).mp PreH27 (i) (by omega)
  have hp28:=(Forall_Znth _ 0 latest).mp PreH28 (i) (by omega)
  have hp17:=(Forall_Znth _ 0 dist).mp PreH17 (i) (by omega)
  have hp18:=(Forall_Znth _ 0 dist).mp PreH18 (i) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_26 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_26 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_26
  left
  intro dist times origins destinations n m k d t a b latest counts arrivals_prefix i cur PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((cur + (Znth i dist (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + (Znth i dist (0 : Int)))) ”
  have hp17:=(Forall_Znth _ 0 dist).mp PreH17 (i) (by omega)
  have hp18:=(Forall_Znth _ 0 dist).mp PreH18 (i) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_46 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_46 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_46
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i j cnt best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((cnt + (Znth j counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + (Znth j counts (0 : Int)))) ”
  have hp39:=(Forall_Znth _ 0 counts).mp PreH39 (j) (by omega)
  have hp40:=(Forall_Znth _ 0 counts).mp PreH40 (j) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_57 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_57 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_57
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth pos current_dist (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth pos current_dist (0 : Int)) - 1)) ”
  have hp32:=(Forall_Znth _ 0 current_dist).mp PreH32 (pos) (by omega)
  have hp33:=(Forall_Znth _ 0 current_dist).mp PreH33 (pos) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_61 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_61 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_61
  left
  intro dist times origins destinations n m k d t a b old_dist old_arrivals new_dist new_arrivals latest counts k_2 pos best i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "arr" ) ) n new_arrivals)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) new_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i new_arrivals (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i new_arrivals (0 : Int)) - 1)) ”
  have hp38:=(Forall_Znth _ 0 new_arrivals).mp PreH38 (i) (by omega)
  have hp39:=(Forall_Znth _ 0 new_arrivals).mp PreH39 (i) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_75 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_75 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_75
  left
  intro dist times origins destinations n m k d t a b final_dist latest counts arrivals k_2 i ans PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))) ”
  have hp37:=(Forall_Znth _ 0 arrivals).mp PreH37 (Znth i destinations 0-1) (by omega)
  have hp38:=(Forall_Znth _ 0 arrivals).mp PreH38 (Znth i destinations 0-1) (by omega)
  have hp30:=(Forall_Znth _ 0 times).mp PreH30 (i) (by omega)
  have hp31:=(Forall_Znth _ 0 times).mp PreH31 (i) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_safety_wit_76 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_76 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_safety_wit_76
  left
  intro dist times origins destinations n m k d t a b final_dist latest counts arrivals k_2 i ans PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int)))) ”
  have hp37:=(Forall_Znth _ 0 arrivals).mp PreH37 (Znth i destinations 0-1) (by omega)
  have hp38:=(Forall_Znth _ 0 arrivals).mp PreH38 (Znth i destinations 0-1) (by omega)
  have hp30:=(Forall_Znth _ 0 times).mp PreH30 (i) (by omega)
  have hp31:=(Forall_Znth _ 0 times).mp PreH31 (i) (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_1
  left
  intro dist times origins destinations n m k d t a b PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "off" ) ) 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "late" ) ) 1000)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
|--
  EX latest_prefix : (List Int), EX counts_prefix : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (latest_prefix)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (counts_prefix)) = (0 : Int)) ” &&
  “ (WorkspacesZeroPrefix latest_prefix counts_prefix (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.seg ( &( "late" ) ) (0 : Int) (0 : Int) latest_prefix)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) (0 : Int) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "off" ) ) (0 : Int) (0 : Int) counts_prefix)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) (0 : Int) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hz:WorkspacesZeroPrefix [] [] 0 := ⟨.nil,.nil⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) ([]:List Int) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) ([]:List Int) ?_
  entailer_pure
  sep_apply_right (naive_C_Rules.IntArray.seg_empty (&("late")) 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty (&("off")) 0 0).2
  sep_apply (naive_C_Rules.IntArray.undef_full_split_to_undef_seg (&("late")) n 1000 (by omega))
  sep_apply (naive_C_Rules.IntArray.undef_full_split_to_undef_seg (&("off")) n 1000 (by omega))
  sep_apply (naive_C_Rules.IntArray.undef_full_split_to_undef_seg (&("arr")) n 1000 (by omega))
  sep_apply (naive_C_Rules.IntArray.undef_seg_to_undef_full (&("arr")) 0 n)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero,Zlength_nil]
  entailer!


theorem proof_of_solve_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_2
  left
  intro dist times origins destinations n m k d t a b latest_prefix counts_prefix i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg ( &( "off" ) ) (0 : Int) (i + 1) (counts_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.seg ( &( "late" ) ) (0 : Int) (i + 1) (latest_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest_prefix_2 : (List Int), EX counts_prefix_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (latest_prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (counts_prefix_2)) = (i + 1)) ” &&
  “ (WorkspacesZeroPrefix latest_prefix_2 counts_prefix_2 (i + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.seg ( &( "late" ) ) (0 : Int) (i + 1) latest_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "off" ) ) (0 : Int) (i + 1) counts_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hz:=workspaces_zero_snoc PreH4 PreH5 PreH2 PreH6
  have hl:Zlength (latest_prefix++[0])=i+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil,PreH4]; omega
  have hc:Zlength (counts_prefix++[0])=i+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil,PreH5]; omega
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest_prefix++[0]) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts_prefix++[0]) ?_
  entailer!


theorem proof_of_solve_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_3
  left
  intro dist times origins destinations n m k d t a b latest_prefix counts_prefix i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.seg ( &( "late" ) ) (0 : Int) i latest_prefix)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) i n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) i n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest : (List Int), EX counts : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) counts) ” &&
  “ (PassengerAggregationPrefix n m times origins destinations (0 : Int) latest counts) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have he:i=n := by omega
  rw [he]
  have hz0:=workspaces_zero_entries PreH4 PreH5 (by omega) PreH6
  have hz:∀s,0≤s ∧ s<n → Znth s latest_prefix 0=0 ∧ Znth s counts_prefix 0=0 := by
    intro s hs; exact hz0 s (by omega)
  have ha:=aggregation_empty n m times origins destinations latest_prefix counts_prefix hz
  have hl0:Forall (fun x:Int => 0≤x) latest_prefix := (Forall_Znth _ 0 _).mpr (by intro j hj; have := (hz j (by omega)).1; omega)
  have hl1:Forall (fun x:Int => x≤100000) latest_prefix := (Forall_Znth _ 0 _).mpr (by intro j hj; have := (hz j (by omega)).1; omega)
  have hc0:Forall (fun x:Int => 0≤x) counts_prefix := (Forall_Znth _ 0 _).mpr (by intro j hj; have := (hz j (by omega)).2; omega)
  have hc1:Forall (fun x:Int => x≤0) counts_prefix := (Forall_Znth _ 0 _).mpr (by intro j hj; have := (hz j (by omega)).2; omega)
  refine Automation.exp_right_rule (CRules := SacContext.rules) latest_prefix ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) counts_prefix ?_
  sep_apply (naive_C_Rules.IntArray.seg_to_full (&("late")) 0 n latest_prefix)
  sep_apply (naive_C_Rules.IntArray.seg_to_full (&("off")) 0 n counts_prefix)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  rel_rw [naive_C_Rules.IntArray.undef_seg_empty]
  rel_rw [naive_C_Rules.IntArray.undef_seg_empty]
  entailer!


theorem proof_of_solve_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_4
  left
  intro dist times origins destinations n m k d t a b latest counts i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full b m destinations)
  ** ((( &( "y" ) )) # Int |-> (((Znth i destinations (0 : Int)) - 1)))
  ** (naive_C_Rules.IntArray.full a m origins)
  ** ((( &( "x" ) )) # Int |-> (((Znth i origins (0 : Int)) - 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) = (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) = (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ (k <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (k >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts) ” &&
  “ (PassengerAggregationPrefix n m times origins destinations i latest counts) ”
  &&  ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hp16:=(Forall_Znth _ 0 origins).mp PreH16 (i) (by omega)
  have hp17:=(Forall_Znth _ 0 destinations).mp PreH17 (i) (by omega)
  have hp:=forall2_Znth (·<·) PreH18 i (by omega)
  entailer! <;> unfold INT_MAX INT_MIN <;> omega


theorem proof_of_solve_entail_wit_5_1 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_5_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_5_1
  left
  intro dist times origins destinations n m k d t a b latest counts i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "off" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) counts_2) ” &&
  “ (PassengerAggregationPrefix n m times origins destinations (i + 1) latest_2 counts_2) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hcsem:=increment_counts PreH33 (Znth i destinations 0) (by omega)
  have hcval0:=(Forall_Znth _ 0 counts).mp PreH36 (Znth i destinations 0-1) (by omega)
  have hcval1:=(Forall_Znth _ 0 counts).mp PreH37 (Znth i destinations 0-1) (by omega)
  have hc0:=forall_replace (fun x:Int => 0≤x) PreH36 (i:=Znth i destinations 0-1) (v:=Znth (Znth i destinations 0-1) counts 0+1) (by omega) (by omega)
  have hcpre:Forall (fun x:Int => x≤i+1) counts := forall_weaken _ _ PreH37 (by intro x hx; omega)
  have hc1:=forall_replace (fun x:Int => x≤i+1) hcpre (i:=Znth i destinations 0-1) (v:=Znth (Znth i destinations 0-1) counts 0+1) (by omega) (by omega)
  have hclen:=Zlength_replace_Znth counts (Znth i destinations 0-1) (Znth (Znth i destinations 0-1) counts 0+1)
  have hlsem:=update_latest PreH32 (Znth i origins 0) (Znth i times 0) (by omega)
  rw [max_eq_right (by omega)] at hlsem
  have ha:=aggregation_step ⟨PreH13,PreH12⟩ PreH38 hlsem hcsem
  have hv0:=(Forall_Znth _ 0 times).mp PreH25 i (by omega)
  have hv1:=(Forall_Znth _ 0 times).mp PreH26 i (by omega)
  have hl0:=forall_replace (fun x:Int => 0≤x) PreH34 (i:=Znth i origins 0-1) (v:=Znth i times 0) (by omega) hv0
  have hl1:=forall_replace (fun x:Int => x≤100000) PreH35 (i:=Znth i origins 0-1) (v:=Znth i times 0) (by omega) hv1
  have hllen:=Zlength_replace_Znth latest (Znth i origins 0-1) (Znth i times 0)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth (Znth i origins 0-1) (Znth i times 0) latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth (Znth i destinations 0-1) (Znth (Znth i destinations 0-1) counts 0+1) counts) ?_
  entailer!


theorem proof_of_solve_entail_wit_5_2 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_5_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_5_2
  left
  intro dist times origins destinations n m k d t a b latest counts i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "off" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) counts_2) ” &&
  “ (PassengerAggregationPrefix n m times origins destinations (i + 1) latest_2 counts_2) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hcsem:=increment_counts PreH33 (Znth i destinations 0) (by omega)
  have hcval0:=(Forall_Znth _ 0 counts).mp PreH36 (Znth i destinations 0-1) (by omega)
  have hcval1:=(Forall_Znth _ 0 counts).mp PreH37 (Znth i destinations 0-1) (by omega)
  have hc0:=forall_replace (fun x:Int => 0≤x) PreH36 (i:=Znth i destinations 0-1) (v:=Znth (Znth i destinations 0-1) counts 0+1) (by omega) (by omega)
  have hcpre:Forall (fun x:Int => x≤i+1) counts := forall_weaken _ _ PreH37 (by intro x hx; omega)
  have hc1:=forall_replace (fun x:Int => x≤i+1) hcpre (i:=Znth i destinations 0-1) (v:=Znth (Znth i destinations 0-1) counts 0+1) (by omega) (by omega)
  have hclen:=Zlength_replace_Znth counts (Znth i destinations 0-1) (Znth (Znth i destinations 0-1) counts 0+1)
  have hlsem:∀s,0≤s ∧ s<n → Znth s latest 0=(if Znth i origins 0=s+1 then max (Znth s latest 0) (Znth i times 0) else Znth s latest 0) := fun s hs => latest_unchanged PreH1 s
  have ha:=aggregation_step ⟨PreH13,PreH12⟩ PreH38 hlsem hcsem
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth (Znth i destinations 0-1) (Znth (Znth i destinations 0-1) counts 0+1) counts) ?_
  entailer!


theorem proof_of_solve_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_6
  left
  intro dist times origins destinations n m k d t a b latest counts i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_prefix : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix)) = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (StationSummaryState n m times origins destinations latest_2 counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (0 : Int) arrivals_prefix)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (0 : Int) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have he:i=m := by omega
  subst i
  have hc:=aggregation_complete PreH21 PreH22 PreH27
  have hz:ArrivalSimulationPrefix n dist latest [] 0 0 := ⟨fun s hs => by omega,Or.inl ⟨rfl,rfl⟩⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (([]:List Int)) ?_
  entailer_pure
  sep_apply_right (naive_C_Rules.IntArray.seg_empty (&("arr")) 0 0).2
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("arr")) n)
  simp only [Zlength_nil]
  entailer!


theorem proof_of_solve_entail_wit_7_1 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_7_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_7_1
  left
  intro dist times origins destinations n m k d t a b latest counts arrivals_prefix i cur PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_prefix_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))) ” &&
  “ (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))) <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix_2)) = (i + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (StationSummaryState n m times origins destinations latest_2 counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix_2 (i + 1) ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) arrivals_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hll:=PreH26.1.1
  have hdb:∀e,0≤e ∧ e<n → 0≤Znth e dist 0 ∧ Znth e dist 0≤100 := by
    intro e he
    by_cases hh:e<n-1
    · exact ⟨(Forall_Znth _ 0 dist).mp PreH17 e (by omega),(Forall_Znth _ 0 dist).mp PreH18 e (by omega)⟩
    · rw [nth_past_end dist e (by omega)]; omega
  have hlb:∀s,0≤s ∧ s<n → 0≤Znth s latest 0 ∧ Znth s latest 0≤100000 := by
    intro s hs
    exact ⟨(Forall_Znth _ 0 latest).mp PreH27 s (by omega),(Forall_Znth _ 0 latest).mp PreH28 s (by omega)⟩
  have hs:=simulation_snoc PreH8 PreH4 PreH31 (new_next:=Znth i latest 0+Znth i dist 0) (Or.inl ⟨by omega,by rfl⟩)
  have hb:=simulation_pending_bound ⟨by omega,by omega⟩ hdb hlb hs
  have hlen:Zlength (arrivals_prefix++[cur])=i+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil,PreH8]; omega
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals_prefix++[cur]) ?_
  entailer!


theorem proof_of_solve_entail_wit_7_2 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_7_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_7_2
  left
  intro dist times origins destinations n m k d t a b latest counts arrivals_prefix i cur PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_prefix_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (cur + (Znth i dist (0 : Int)))) ” &&
  “ ((cur + (Znth i dist (0 : Int))) <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix_2)) = (i + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (StationSummaryState n m times origins destinations latest_2 counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix_2 (i + 1) (cur + (Znth i dist (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) arrivals_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hll:=PreH26.1.1
  have hdb:∀e,0≤e ∧ e<n → 0≤Znth e dist 0 ∧ Znth e dist 0≤100 := by
    intro e he
    by_cases hh:e<n-1
    · exact ⟨(Forall_Znth _ 0 dist).mp PreH17 e (by omega),(Forall_Znth _ 0 dist).mp PreH18 e (by omega)⟩
    · rw [nth_past_end dist e (by omega)]; omega
  have hlb:∀s,0≤s ∧ s<n → 0≤Znth s latest 0 ∧ Znth s latest 0≤100000 := by
    intro s hs
    exact ⟨(Forall_Znth _ 0 latest).mp PreH27 s (by omega),(Forall_Znth _ 0 latest).mp PreH28 s (by omega)⟩
  have hs:=simulation_snoc PreH8 PreH4 PreH31 (new_next:=cur+Znth i dist 0) (Or.inr ⟨by omega,by rfl⟩)
  have hb:=simulation_pending_bound ⟨by omega,by omega⟩ hdb hlb hs
  have hlen:Zlength (arrivals_prefix++[cur])=i+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil,PreH8]; omega
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals_prefix++[cur]) ?_
  entailer!


theorem proof_of_solve_entail_wit_7_3 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_7_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_7_3
  left
  intro dist times origins destinations n m k d t a b latest counts arrivals_prefix i cur PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_prefix_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth i latest (0 : Int))) ” &&
  “ ((Znth i latest (0 : Int)) <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix_2)) = (i + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (StationSummaryState n m times origins destinations latest_2 counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix_2 (i + 1) (Znth i latest (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) arrivals_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hll:=PreH26.1.1
  have hdb:∀e,0≤e ∧ e<n → 0≤Znth e dist 0 ∧ Znth e dist 0≤100 := by
    intro e he
    by_cases hh:e<n-1
    · exact ⟨(Forall_Znth _ 0 dist).mp PreH17 e (by omega),(Forall_Znth _ 0 dist).mp PreH18 e (by omega)⟩
    · rw [nth_past_end dist e (by omega)]; omega
  have hlb:∀s,0≤s ∧ s<n → 0≤Znth s latest 0 ∧ Znth s latest 0≤100000 := by
    intro s hs
    exact ⟨(Forall_Znth _ 0 latest).mp PreH27 s (by omega),(Forall_Znth _ 0 latest).mp PreH28 s (by omega)⟩
  have hlast:Znth i dist 0=0:=nth_past_end dist i (by omega)
  have hs:=simulation_snoc PreH8 PreH4 PreH31 (new_next:=Znth i latest 0) (Or.inl ⟨by omega,by omega⟩)
  have hb:=simulation_pending_bound ⟨by omega,by omega⟩ hdb hlb hs
  have hlen:Zlength (arrivals_prefix++[cur])=i+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil,PreH8]; omega
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals_prefix++[cur]) ?_
  entailer!


theorem proof_of_solve_entail_wit_7_4 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_7_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_7_4
  left
  intro dist times origins destinations n m k d t a b latest counts arrivals_prefix i cur PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_prefix_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix_2)) = (i + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (StationSummaryState n m times origins destinations latest_2 counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ (ArrivalSimulationPrefix n dist latest_2 arrivals_prefix_2 (i + 1) cur) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) arrivals_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hll:=PreH26.1.1
  have hdb:∀e,0≤e ∧ e<n → 0≤Znth e dist 0 ∧ Znth e dist 0≤100 := by
    intro e he
    by_cases hh:e<n-1
    · exact ⟨(Forall_Znth _ 0 dist).mp PreH17 e (by omega),(Forall_Znth _ 0 dist).mp PreH18 e (by omega)⟩
    · rw [nth_past_end dist e (by omega)]; omega
  have hlb:∀s,0≤s ∧ s<n → 0≤Znth s latest 0 ∧ Znth s latest 0≤100000 := by
    intro s hs
    exact ⟨(Forall_Znth _ 0 latest).mp PreH27 s (by omega),(Forall_Znth _ 0 latest).mp PreH28 s (by omega)⟩
  have hlast:Znth i dist 0=0:=nth_past_end dist i (by omega)
  have hs:=simulation_snoc PreH8 PreH4 PreH31 (new_next:=cur) (Or.inr ⟨by omega,by omega⟩)
  have hb:=simulation_pending_bound ⟨by omega,by omega⟩ hdb hlb hs
  have hlen:Zlength (arrivals_prefix++[cur])=i+1 := by simp only [Zlength_app,Zlength_cons,Zlength_nil,PreH8]; omega
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals_prefix++[cur]) ?_
  entailer!


theorem proof_of_solve_entail_wit_8 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_8
  left
  intro dist times origins destinations n m k d t a b latest counts arrivals_prefix i cur PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** (naive_C_Rules.IntArray.full d (n - 1) dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.seg ( &( "arr" ) ) (0 : Int) i arrivals_prefix)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) i n)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals : (List Int),
  “ ((0 : Int) <= k) ” &&
  “ (k <= k) ” &&
  “ (k <= 100000) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k k dist times origins destinations current_dist latest_2 counts_2 arrivals) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have he:i=n := by omega
  rw [he]
  have hs:=simulation_complete (n:=n) (arrivals:=arrivals_prefix) (by omega) (by omega) (by simpa only [he] using PreH29)
  have hl:=PreH24.1.1
  have hc:=PreH24.2.1
  have hd0:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0 := fun e he => (Forall_Znth _ 0 dist).mp PreH15 e (by omega)
  have hdb:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0 ∧ Znth e dist 0≤100 := fun e he => ⟨hd0 e he,(Forall_Znth _ 0 dist).mp PreH16 e (by omega)⟩
  have hlb:∀s,0≤s ∧ s<n → Znth s latest 0≤100000 := fun s he => (Forall_Znth _ 0 latest).mp PreH26 s (by omega)
  have hab:=schedule_bounds hs hdb hlb
  have ha0:Forall (fun x:Int => 0≤x) arrivals_prefix := (Forall_Znth _ 0 _).mpr (by intro j hj; exact (hab j (by omega)).1)
  have ha1:Forall (fun x:Int => x≤200000) arrivals_prefix := (Forall_Znth _ 0 _).mpr (by intro j hj; have hh:=(hab j (by omega)).2; omega)
  have hcanon:CanonicalBusState n m times origins destinations dist latest counts arrivals_prefix := ⟨PreH24,hs⟩
  have hprog:BoosterProgress n m k k dist times origins destinations dist latest counts arrivals_prefix := by
    unfold BoosterProgress
    rw [Int.sub_self]
    exact ⟨PreH24.1,PreH24.2,zero_budget_feasible PreH11 hd0,hs,canonical_zero_optimal hcanon PreH11 hd0⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) (dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals_prefix) ?_
  sep_apply (naive_C_Rules.IntArray.seg_to_full (&("arr")) 0 n arrivals_prefix)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  rel_rw [naive_C_Rules.IntArray.undef_seg_empty]
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("i")) n)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("cur")) cur)
  entailer!


theorem proof_of_solve_entail_wit_9 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_9
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 (0 : Int) (0 : Int) (-1)) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) current_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hc:=edge_choice_empty n current_dist counts latest arrivals
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  entailer!


theorem proof_of_solve_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_10
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
  “ ((0 : Int) < ((@Znth Int) (i) (current_dist_2) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 i best pos) ” &&
  “ (MarginalBenefitScan counts_2 latest_2 arrivals_2 i (i + 1) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) current_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hs:=scan_empty counts latest arrivals i
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  entailer!


theorem proof_of_solve_entail_wit_11 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_11
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i j cnt best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= (cnt + (Znth j counts (0 : Int)))) ” &&
  “ ((cnt + (Znth j counts (0 : Int))) <= m) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
  “ ((0 : Int) < ((@Znth Int) (i) (current_dist_2) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 i best pos) ” &&
  “ (MarginalBenefitScan counts_2 latest_2 arrivals_2 i (j + 1) (cnt + (Znth j counts (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) current_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hscan:=scan_step PreH8 PreH46 PreH1
  have hsvalue:=((scan_indexed ..).mp hscan).1
  have hb:=counts_interval_bounds PreH44.2.1 (by omega) (i+1) (j+1) (by omega) (by omega)
  rw [←hsvalue] at hb
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  entailer!


theorem proof_of_solve_entail_wit_12_1 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_12_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_12_1
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i j cnt best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= m) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) < ((@Znth Int) (i) (current_dist_2) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 i best pos) ” &&
  “ (EdgeMarginalBenefit n counts_2 latest_2 arrivals_2 i cnt) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) current_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have he:j=n:=by omega
  have hscan:MarginalBenefitScan counts latest arrivals i n cnt:=by simpa only [he] using PreH45
  have hb:=scan_to_benefit_end PreH6 hscan
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  entailer!


theorem proof_of_solve_entail_wit_12_2 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_12_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_12_2
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i j cnt best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (cnt + (Znth j counts (0 : Int)))) ” &&
  “ ((cnt + (Znth j counts (0 : Int))) <= m) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) < ((@Znth Int) (i) (current_dist_2) ((0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 i best pos) ” &&
  “ (EdgeMarginalBenefit n counts_2 latest_2 arrivals_2 i (cnt + (Znth j counts (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) current_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hb:=scan_to_benefit_stop ⟨PreH8,PreH2⟩ PreH46 PreH1
  have hbounds:=benefit_bounds PreH44.2.1 (by omega) PreH6 hb
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  entailer!


theorem proof_of_solve_entail_wit_13_1 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_13_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_13_1
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i cnt best pos j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= m) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 (i + 1) cnt i) ”
  &&  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:=inputs_of_forall ⟨PreH16,PreH17⟩ ⟨PreH18,PreH19⟩ PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  have hsh:=progress_shapes PreH31
  have hbounds:=progress_bounds hi PreH31
  have hc:=edge_choice_step ⟨PreH5,PreH6⟩ PreH15 PreH33 PreH32
  rw [max_eq_right (by omega),if_pos PreH1] at hc
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("j")) j)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("cnt")) cnt)
  entailer!


theorem proof_of_solve_entail_wit_13_2 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_13_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_13_2
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i cnt best pos j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < (i + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 (i + 1) best pos) ”
  &&  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:=inputs_of_forall ⟨PreH16,PreH17⟩ ⟨PreH18,PreH19⟩ PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  have hsh:=progress_shapes PreH31
  have hbounds:=progress_bounds hi PreH31
  have hc:=edge_choice_step ⟨PreH5,PreH6⟩ PreH15 PreH33 PreH32
  rw [max_eq_left PreH1,if_neg (by omega)] at hc
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("j")) j)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("cnt")) cnt)
  entailer!


theorem proof_of_solve_entail_wit_13_3 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_13_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_13_3
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < (i + 1)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (EdgeChoicePrefix n current_dist_2 counts_2 latest_2 arrivals_2 (i + 1) best pos) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) current_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hc:=edge_choice_skip PreH1 PreH40
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  entailer!


theorem proof_of_solve_entail_wit_14 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_14 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_14
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) ((@replace_Znth Int) (pos) (((Znth pos current_dist (0 : Int)) - 1)) (current_dist)))
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX old_dist : (List Int), EX old_arrivals : (List Int), EX new_dist : (List Int), EX new_arrivals : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < (n - 1)) ” &&
  “ ((0 : Int) < best) ” &&
  “ (best <= m) ” &&
  “ ((pos + 1) <= (pos + 1)) ” &&
  “ ((pos + 1) <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (old_dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (new_dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (old_arrivals)) = n) ” &&
  “ (((@Zlength Int) (new_arrivals)) = n) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest_2 counts_2 old_arrivals) ” &&
  “ (BestBoostChoice n old_dist counts_2 latest_2 old_arrivals best pos) ” &&
  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest_2 pos (pos + 1)) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) new_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n new_arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:i=n-1:=by omega
  have hchoice:BestBoostChoice n current_dist counts latest arrivals best pos:=by simpa only [BestBoostChoice,hi] using PreH41
  have hpos:=choice_selected PreH41 (by omega)
  have hrepair:=repair_initial PreH28 ⟨PreH2,by omega⟩ (arrivals:=arrivals) (latest:=latest)
  have hv:0<Znth pos current_dist 0:=hpos.2.2.1
  have hupper:=(Forall_Znth _ 0 current_dist).mp PreH33 pos (by omega)
  have hdl:=Zlength_replace_Znth current_dist pos (Znth pos current_dist 0-1)
  have hd0:=forall_replace (fun x:Int => 0≤x) PreH32 (i:=pos) (v:=Znth pos current_dist 0-1) (by omega) (by omega)
  have hd1:=forall_replace (fun x:Int => x≤100) PreH33 (i:=pos) (v:=Znth pos current_dist 0-1) (by omega) (by omega)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth pos (Znth pos current_dist 0-1) current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  entailer!


theorem proof_of_solve_entail_wit_15 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_15 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_15
  left
  intro dist times origins destinations n m k d t a b old_dist old_arrivals new_dist new_arrivals latest counts k_2 pos best i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
  ** (naive_C_Rules.IntArray.full d (n - 1) new_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX old_dist_2 : (List Int), EX old_arrivals_2 : (List Int), EX new_dist_2 : (List Int), EX new_arrivals_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < (n - 1)) ” &&
  “ ((0 : Int) < best) ” &&
  “ (best <= m) ” &&
  “ ((pos + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (old_dist_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (new_dist_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (old_arrivals_2)) = n) ” &&
  “ (((@Zlength Int) (new_arrivals_2)) = n) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals_2) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist_2 latest_2 counts_2 old_arrivals_2) ” &&
  “ (BestBoostChoice n old_dist_2 counts_2 latest_2 old_arrivals_2 best pos) ” &&
  “ (ArrivalRepairProgress n old_dist_2 old_arrivals_2 new_dist_2 new_arrivals_2 latest_2 pos (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) new_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n new_arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hsame:=Znth_replace_Znth_Same 0 new_arrivals i (Znth i new_arrivals 0-1) (by omega)
  have hb:Znth i latest 0≤Znth i new_arrivals 0-1:=by rw [hsame] at PreH1; exact PreH1
  have hrepair:=repair_step ⟨PreH6,PreH10⟩ PreH2 PreH30 PreH43 hb
  have hchoice:=choice_selected PreH42 PreH8
  have hf:=(feasible_indexed ..).mp PreH41.2.2.1
  have hpos:=arrival_after_positive_edge PreH41.2.2.2.1 ⟨PreH6,PreH7⟩
    (fun e he => (hf.2.1 e he).1) hchoice.2.2.1 i ⟨by omega,PreH2⟩
  have hold:=((repair_prefix_iff ..).mp PreH43).2.2.2 i ⟨le_refl _,PreH2⟩
  have hv:=(Forall_Znth _ 0 new_arrivals).mp PreH40 i (by omega)
  have ha0:=forall_replace (fun x:Int => 0≤x) PreH39 (i:=i) (v:=Znth i new_arrivals 0-1) (by omega) (by omega)
  have ha1:=forall_replace (fun x:Int => x≤200000) PreH40 (i:=i) (v:=Znth i new_arrivals 0-1) (by omega) (by omega)
  have hal:=Zlength_replace_Znth new_arrivals i (Znth i new_arrivals 0-1)
  refine Automation.exp_right_rule (CRules := SacContext.rules) (old_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (old_arrivals) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (new_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth i (Znth i new_arrivals 0-1) new_arrivals) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  entailer!


theorem proof_of_solve_entail_wit_16_1 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_16_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_16_1
  left
  intro dist times origins destinations n m k d t a b old_dist old_arrivals new_dist new_arrivals latest counts k_2 pos best i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full d (n - 1) new_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n new_arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals : (List Int),
  “ ((0 : Int) <= (k_2 - 1)) ” &&
  “ ((k_2 - 1) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k (k_2 - 1) dist times origins destinations current_dist latest_2 counts_2 arrivals) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:=inputs_of_forall ⟨PreH11,PreH12⟩ ⟨PreH13,PreH14⟩ PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  have he:i=n:=by omega
  have hout:=repair_done (n:=n) (edge:=pos) (by omega) (by simpa only [he] using PreH42)
  have hp:=progress_after_repair hi PreH40 PreH41 PreH7 PreH27 PreH29 hout
  have hbounds:=progress_bounds hi hp
  refine Automation.exp_right_rule (CRules := SacContext.rules) (new_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (new_arrivals) ?_
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("i")) i)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("best")) best)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("pos")) pos)
  entailer!


theorem proof_of_solve_entail_wit_16_2 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_16_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_16_2
  left
  intro dist times origins destinations n m k d t a b old_dist old_arrivals new_dist new_arrivals latest counts k_2 pos best i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full d (n - 1) new_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX current_dist : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals : (List Int),
  “ ((0 : Int) <= (k_2 - 1)) ” &&
  “ ((k_2 - 1) <= k) ” &&
  “ (k <= 100000) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (((@Zlength Int) (current_dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (latest_2)) = n) ” &&
  “ (((@Zlength Int) (counts_2)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k (k_2 - 1) dist times origins destinations current_dist latest_2 counts_2 arrivals) ”
  &&  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:=inputs_of_forall ⟨PreH12,PreH13⟩ ⟨PreH14,PreH15⟩ PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  have hsame:=Znth_replace_Znth_Same 0 new_arrivals i (Znth i new_arrivals 0-1) (by omega)
  have hb:Znth i new_arrivals 0-1<Znth i latest 0:=by rw [hsame] at PreH1; exact PreH1
  have hout:=repair_break ⟨PreH6,PreH10⟩ PreH2 PreH30 PreH43 hb
  have hal:Zlength (replace_Znth i (Znth i new_arrivals 0-1) new_arrivals)=n:=(Zlength_replace_Znth new_arrivals i _).trans PreH30
  have hp:=progress_after_repair hi PreH41 PreH42 PreH8 PreH28 hal hout
  have hbounds:=progress_bounds hi hp
  refine Automation.exp_right_rule (CRules := SacContext.rules) (new_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (replace_Znth i (Znth i new_arrivals 0-1) new_arrivals) ?_
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("i")) i)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("best")) best)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("pos")) pos)
  entailer!


theorem proof_of_solve_entail_wit_17_1 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_17_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_17_1
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX final_dist : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * 200000)) ” &&
  “ ((0 : Int) <= 2000000000) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (OptimizedBusState n m k dist times origins destinations final_dist latest_2 counts_2 arrivals_2) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) destinations) ” &&
  “ (TravelSumPrefix m times destinations arrivals_2 (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:=inputs_of_forall ⟨PreH5,PreH6⟩ ⟨PreH7,PreH8⟩ PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  have he:k_2=0:=by omega
  have hopt:OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals:=by
    simpa only [BoosterProgress,OptimizedBusState,he,Int.sub_zero] using PreH32
  have hdest:Forall (fun x:Int => 1≤x) destinations := (Forall_Znth _ 0 _).mpr (by
    intro p hp
    have hh:=hi.2.2.2.2.2.2.2 p (by have hlen:=hi.2.2.2.2.2.1; omega)
    omega)
  have hzero:TravelSumPrefix m times destinations arrivals 0 0 := by
    unfold TravelSumPrefix
    rw [subset_indicator,sum_Z_range_empty 0 0 _ (by omega)]
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  entailer!


theorem proof_of_solve_entail_wit_17_2 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_17_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_17_2
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX final_dist : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * 200000)) ” &&
  “ ((0 : Int) <= 2000000000) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (OptimizedBusState n m k dist times origins destinations final_dist latest_2 counts_2 arrivals_2) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) destinations) ” &&
  “ (TravelSumPrefix m times destinations arrivals_2 (0 : Int) (0 : Int)) ”
  &&  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:=inputs_of_forall ⟨PreH12,PreH13⟩ ⟨PreH14,PreH15⟩ PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  have he:i=n-1:=by omega
  have hz:best=0:=by
    by_contra hn
    have hp:=choice_selected PreH40 (by omega)
    have hh:=hp.1.1
    omega
  have hc:BestBoostChoice n current_dist counts latest arrivals 0 pos:=by simpa only [BestBoostChoice,he,hz] using PreH40
  have hopt:=zero_best_optimized hi PreH39 (by omega) hc
  have hdest:Forall (fun x:Int => 1≤x) destinations := (Forall_Znth _ 0 _).mpr (by
    intro p hp
    have hh:=hi.2.2.2.2.2.2.2 p (by have hlen:=hi.2.2.2.2.2.1; omega)
    omega)
  have hzero:TravelSumPrefix m times destinations arrivals 0 0 := by
    unfold TravelSumPrefix
    rw [subset_indicator,sum_Z_range_empty 0 0 _ (by omega)]
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("best")) best)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("pos")) pos)
  entailer!


theorem proof_of_solve_entail_wit_17_3 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_17_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_17_3
  left
  intro dist times origins destinations n m k d t a b current_dist latest counts arrivals k_2 i best pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.full d (n - 1) current_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX final_dist : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * 200000)) ” &&
  “ ((0 : Int) <= 2000000000) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (OptimizedBusState n m k dist times origins destinations final_dist latest_2 counts_2 arrivals_2) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) destinations) ” &&
  “ (TravelSumPrefix m times destinations arrivals_2 (0 : Int) (0 : Int)) ”
  &&  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:=inputs_of_forall ⟨PreH13,PreH14⟩ ⟨PreH15,PreH16⟩ PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  have he:i=n-1:=by omega
  have hc:BestBoostChoice n current_dist counts latest arrivals 0 pos:=by simpa only [BestBoostChoice,he,PreH1] using PreH41
  have hopt:=zero_best_optimized hi PreH40 (by omega) hc
  have hdest:Forall (fun x:Int => 1≤x) destinations := (Forall_Znth _ 0 _).mpr (by
    intro p hp
    have hh:=hi.2.2.2.2.2.2.2 p (by have hlen:=hi.2.2.2.2.2.1; omega)
    omega)
  have hzero:TravelSumPrefix m times destinations arrivals 0 0 := by
    unfold TravelSumPrefix
    rw [subset_indicator,sum_Z_range_empty 0 0 _ (by omega)]
  refine Automation.exp_right_rule (CRules := SacContext.rules) (current_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("best")) best)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("pos")) pos)
  entailer!


theorem proof_of_solve_entail_wit_18 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_18 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_18
  left
  intro dist times origins destinations n m k d t a b final_dist latest counts arrivals k_2 i ans PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= (i * 200000)) ” &&
  “ (ans <= 2000000000) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) destinations) ” &&
  “ (TravelSumPrefix m times destinations arrivals i ans) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hdest0:=(Forall_Znth _ 0 destinations).mp PreH29 i (by omega)
  have hdest1:=(Forall_Znth _ 0 destinations).mp PreH23 i (by omega)
  entailer!


theorem proof_of_solve_entail_wit_19 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_19 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_19
  left
  intro dist times origins destinations n m k d t a b final_dist latest counts arrivals k_2 i ans PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX final_dist_2 : (List Int), EX latest_2 : (List Int), EX counts_2 : (List Int), EX arrivals_2 : (List Int),
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))) ” &&
  “ (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= ((i + 1) * 200000)) ” &&
  “ (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= 2000000000) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 10000) ” &&
  “ (((@Zlength Int) (dist)) = (n - 1)) ” &&
  “ (((@Zlength Int) (times)) = m) ” &&
  “ (((@Zlength Int) (origins)) = m) ” &&
  “ (((@Zlength Int) (destinations)) = m) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) times) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) origins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations) ” &&
  “ (OptimizedBusState n m k dist times origins destinations final_dist_2 latest_2 counts_2 arrivals_2) ” &&
  “ (((@Zlength Int) (arrivals_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) destinations) ” &&
  “ (TravelSumPrefix m times destinations arrivals_2 (i + 1) ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) final_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
  have hi:=inputs_of_forall ⟨PreH20,PreH21⟩ ⟨PreH22,PreH23⟩ PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34
  have hb:=optimized_travel_bound hi PreH35 PreH38 ⟨PreH15,PreH11⟩
  have hs:=travel_prefix_step m times destinations arrivals i ans ⟨PreH15,PreH11⟩ PreH40
  refine Automation.exp_right_rule (CRules := SacContext.rules) (final_dist) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (latest) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (counts) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (arrivals) ?_
  entailer!


private theorem discard_workspace (x n:Int) (values:List Int) (hn:0≤n ∧ n≤1000) :
    naive_C_Rules.IntArray.full x n values ** naive_C_Rules.IntArray.undef_seg x n 1000 |--
      naive_C_Rules.IntArray.undef_full x 1000 := by
  sep_apply (naive_C_Rules.IntArray.full_to_undef_full x n values)
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg x n)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  simpa only [Int.zero_mul,Int.add_zero,Int.sub_zero] using
    (naive_C_Rules.IntArray.undef_seg_merge_to_undef_full x 0 n 1000 hn)

theorem proof_of_solve_entail_wit_20 : SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_20 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal.solve_entail_wit_20
  left
  intro dist times origins destinations n m k d t a b final_dist latest counts arrivals k_2 i ans PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full d (n - 1) final_dist)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.full ( &( "late" ) ) n latest)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "late" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "off" ) ) n counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "off" ) ) n 1000)
  ** (naive_C_Rules.IntArray.full ( &( "arr" ) ) n arrivals)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX final_dist_2 : (List Int),
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans) ”
  &&  (naive_C_Rules.IntArray.full d (n - 1) final_dist_2)
  ** (naive_C_Rules.IntArray.full t m times)
  ** (naive_C_Rules.IntArray.full a m origins)
  ** (naive_C_Rules.IntArray.full b m destinations)
  ** (naive_C_Rules.IntArray.undef_full ( &( "late" ) ) 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "off" ) ) 1000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "arr" ) ) 1000)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |->_)
  have he:i=m:=by omega
  have ht:=travel_prefix_done m times destinations arrivals ans (by simpa only [he] using PreH30)
  have hmin:=optimized_total PreH25 ht
  refine Automation.exp_right_rule (CRules := SacContext.rules) (final_dist) ?_
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("i")) i)
  sep_apply (naive_C_Rules.store_int_undef_store_int (&("k")) k_2)
  sep_apply (discard_workspace (&("late")) n latest (by omega))
  sep_apply (discard_workspace (&("off")) n counts (by omega))
  sep_apply (discard_workspace (&("arr")) n arrivals (by omega))
  entailer!


end SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_proof_manual
