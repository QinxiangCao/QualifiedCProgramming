import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P056_630I_parking_lot_goalSacContext : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules.store_stringLit

noncomputable def power4_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) ,
forall (PreH1 : ((-1) <= e)) (PreH2 : (e <= 27)) ,
  ((( &( "r" ) )) # Int64 |->_)
  ** ((( &( "e" ) )) # Int |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power4_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (e_2 = (-1))) (PreH3 : (r = 1)) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def power4_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : (e <= 27)) (PreH4 : (r = (Z.pow (4) ((e - e_2))))) (PreH5 : (1 <= r)) (PreH6 : (r <= (Z.pow (4) (27)))) (PreH7 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def power4_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : (e = (-1))) (PreH3 : (e_2 = (-1))) (PreH4 : (r = 1)) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ False ”

noncomputable def power4_safety_wit_5 [programVariables : CEnv] : Prop :=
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

noncomputable def power4_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((r * 4) <= 9223372036854775807) ”

noncomputable def power4_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((-9223372036854775808) <= (r * 4)) ”

noncomputable def power4_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def power4_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> ((r * 4)))
|--
  “ ((e_2 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (e_2 - 1)) ”

noncomputable def power4_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((( &( "e" ) )) # Int |-> (e_2))
  ** ((( &( "r" ) )) # Int64 |-> ((r * 4)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def power4_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def power4_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def power4_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  (((0 : Int) < (e_2 - 1)) -> ((r * 4) <= (Z.pow (4) (26))))

noncomputable def power4_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((r * 4) <= (Z.pow (4) (27)))

noncomputable def power4_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 > (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  ((r * 4) = (Z.pow (4) ((e - (e_2 - 1)))))

noncomputable def power4_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 <= (0 : Int))) (PreH2 : (e = (-1))) (PreH3 : (e_2 = (-1))) (PreH4 : (r = 1)) ,
  TT && emp 
|--
  “ (e = (-1)) ” &&
  “ (r = 1) ”
  &&  emp

noncomputable def power4_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def power4_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (e : Int) (e_2 : Int) (r : Int) ,
forall (PreH1 : (e_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= e_2)) (PreH3 : (e_2 <= e)) (PreH4 : (e <= 27)) (PreH5 : (r = (Z.pow (4) ((e - e_2))))) (PreH6 : (1 <= r)) (PreH7 : (r <= (Z.pow (4) (27)))) (PreH8 : (((0 : Int) < e_2) -> (r <= (Z.pow (4) (26))))) ,
  (r = (Z.pow (4) (e)))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : (n <= 30)) ,
  ((( &( "first" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((n - 3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 3)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : (n <= 30)) ,
  ((( &( "first" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) ,
forall (PreH1 : ((n - 3) = (-1))) (PreH2 : (retval = 1)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) ,
  ((( &( "first" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ False ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 3))) (PreH2 : (retval = (Z.pow (4) ((n - 3))))) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |->_)
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((n - 4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 4)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 3))) (PreH2 : (retval = (Z.pow (4) ((n - 3))))) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |->_)
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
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

noncomputable def solver_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((24 * retval) + (((n - 3) * 36) * retval_2)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((-9223372036854775808) <= ((24 * retval) + (((n - 3) * 36) * retval_2))) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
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

noncomputable def solver_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((24 * retval) + (((n - 3) * 36) * retval_2)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((-9223372036854775808) <= ((24 * retval) + (((n - 3) * 36) * retval_2))) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((((n - 3) * 36) * retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((n - 3) * 36) * retval_2)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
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

noncomputable def solver_safety_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((((n - 3) * 36) * retval_2) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((-9223372036854775808) <= (((n - 3) * 36) * retval_2)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((n - 3) * 36) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((n - 3) * 36)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (((n - 3) * 36) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((n - 3) * 36)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((n - 3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 3)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((n - 3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 3)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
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

noncomputable def solver_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((24 * retval) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((-9223372036854775808) <= (24 * retval)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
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

noncomputable def solver_safety_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((24 * retval) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((-9223372036854775808) <= (24 * retval)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (24 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 24) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (24 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 24) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (36 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 36) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ((( &( "second" ) )) # Int64 |-> (retval_2))
  ** ((( &( "first" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (36 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 36) ”

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 4))) (PreH2 : (retval_2 = (Z.pow (4) ((n - 4))))) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.Spec  n ((24 * retval) + (((n - 3) * 36) * retval_2)))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((n - 4) = (-1))) (PreH2 : (retval_2 = 1)) (PreH3 : ((0 : Int) <= (n - 3))) (PreH4 : (retval = (Z.pow (4) ((n - 3))))) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.Spec  n ((24 * retval) + (((n - 3) * 36) * 1)))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : (3 <= n)) (PreH2 : (n <= 30)) ,
  TT && emp 
|--
  “ ((-1) <= (n - 3)) ” &&
  “ ((n - 3) <= 27) ” &&
  “ (3 <= n) ” &&
  “ (n <= 30) ”
  &&  emp

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= (n - 3))) (PreH2 : (retval = (Z.pow (4) ((n - 3))))) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) ,
  TT && emp 
|--
  “ ((-1) <= (n - 4)) ” &&
  “ ((n - 4) <= 27) ” &&
  “ ((0 : Int) <= (n - 3)) ” &&
  “ (retval = (Z.pow (4) ((n - 3)))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 30) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_power4_safety_wit_1 : power4_safety_wit_1 (programVariables := programVariables)
  proof_of_power4_safety_wit_2 : power4_safety_wit_2 (programVariables := programVariables)
  proof_of_power4_safety_wit_3 : power4_safety_wit_3 (programVariables := programVariables)
  proof_of_power4_safety_wit_4 : power4_safety_wit_4 (programVariables := programVariables)
  proof_of_power4_safety_wit_6 : power4_safety_wit_6 (programVariables := programVariables)
  proof_of_power4_safety_wit_7 : power4_safety_wit_7 (programVariables := programVariables)
  proof_of_power4_safety_wit_8 : power4_safety_wit_8 (programVariables := programVariables)
  proof_of_power4_return_wit_1 : power4_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_power4_safety_wit_5 : power4_safety_wit_5 (programVariables := programVariables)
  proof_of_power4_entail_wit_1 : power4_entail_wit_1 (programVariables := programVariables)
  proof_of_power4_entail_wit_2 : power4_entail_wit_2 (programVariables := programVariables)
  proof_of_power4_return_wit_2 : power4_return_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_goal
