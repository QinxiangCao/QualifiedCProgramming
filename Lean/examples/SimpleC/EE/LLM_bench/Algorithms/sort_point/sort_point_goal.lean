import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program
import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sort_point_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def cmp_polar_values_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "adx" ) )) # Int |->_)
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((a_x - gx) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_x - gx)) ”

noncomputable def cmp_polar_values_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "ady" ) )) # Int |->_)
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((a_y - gy) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_y - gy)) ”

noncomputable def cmp_polar_values_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "bdx" ) )) # Int |->_)
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((b_x - gx) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b_x - gx)) ”

noncomputable def cmp_polar_values_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "bdy" ) )) # Int |->_)
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((b_y - gy) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b_y - gy)) ”

noncomputable def cmp_polar_values_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "cr" ) )) # Int |->_)
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))) ”

noncomputable def cmp_polar_values_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "cr" ) )) # Int |->_)
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (((a_y - gy) * (b_x - gx)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((a_y - gy) * (b_x - gx))) ”

noncomputable def cmp_polar_values_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "cr" ) )) # Int |->_)
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (((a_x - gx) * (b_y - gy)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((a_x - gx) * (b_y - gy))) ”

noncomputable def cmp_polar_values_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "da" ) )) # Int |->_)
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))) ”

noncomputable def cmp_polar_values_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "da" ) )) # Int |->_)
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (((a_y - gy) * (a_y - gy)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((a_y - gy) * (a_y - gy))) ”

noncomputable def cmp_polar_values_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "da" ) )) # Int |->_)
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (((a_x - gx) * (a_x - gx)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((a_x - gx) * (a_x - gx))) ”

noncomputable def cmp_polar_values_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "db" ) )) # Int |->_)
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))) ”

noncomputable def cmp_polar_values_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "db" ) )) # Int |->_)
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (((b_y - gy) * (b_y - gy)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((b_y - gy) * (b_y - gy))) ”

noncomputable def cmp_polar_values_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "db" ) )) # Int |->_)
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (((b_x - gx) * (b_x - gx)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((b_x - gx) * (b_x - gx))) ”

noncomputable def cmp_polar_values_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "ah" ) )) # Int |->_)
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((-10000) <= gx)) (PreH2 : (gx <= 10000)) (PreH3 : ((-10000) <= gy)) (PreH4 : (gy <= 10000)) (PreH5 : ((-10000) <= a_x)) (PreH6 : (a_x <= 10000)) (PreH7 : ((-10000) <= a_y)) (PreH8 : (a_y <= 10000)) (PreH9 : ((-10000) <= b_x)) (PreH10 : (b_x <= 10000)) (PreH11 : ((-10000) <= b_y)) (PreH12 : (b_y <= 10000)) ,
  ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_y - gy) > (0 : Int))) (PreH2 : ((-10000) <= gx)) (PreH3 : (gx <= 10000)) (PreH4 : ((-10000) <= gy)) (PreH5 : (gy <= 10000)) (PreH6 : ((-10000) <= a_x)) (PreH7 : (a_x <= 10000)) (PreH8 : ((-10000) <= a_y)) (PreH9 : (a_y <= 10000)) (PreH10 : ((-10000) <= b_x)) (PreH11 : (b_x <= 10000)) (PreH12 : ((-10000) <= b_y)) (PreH13 : (b_y <= 10000)) ,
  ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_y - gy) <= (0 : Int))) (PreH2 : ((-10000) <= gx)) (PreH3 : (gx <= 10000)) (PreH4 : ((-10000) <= gy)) (PreH5 : (gy <= 10000)) (PreH6 : ((-10000) <= a_x)) (PreH7 : (a_x <= 10000)) (PreH8 : ((-10000) <= a_y)) (PreH9 : (a_y <= 10000)) (PreH10 : ((-10000) <= b_x)) (PreH11 : (b_x <= 10000)) (PreH12 : ((-10000) <= b_y)) (PreH13 : (b_y <= 10000)) ,
  ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_y - gy) = (0 : Int))) (PreH2 : ((a_y - gy) <= (0 : Int))) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)) ,
  ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_x - gx) >= (0 : Int))) (PreH2 : ((a_y - gy) = (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_y - gy) > (0 : Int))) (PreH2 : ((-10000) <= gx)) (PreH3 : (gx <= 10000)) (PreH4 : ((-10000) <= gy)) (PreH5 : (gy <= 10000)) (PreH6 : ((-10000) <= a_x)) (PreH7 : (a_x <= 10000)) (PreH8 : ((-10000) <= a_y)) (PreH9 : (a_y <= 10000)) (PreH10 : ((-10000) <= b_x)) (PreH11 : (b_x <= 10000)) (PreH12 : ((-10000) <= b_y)) (PreH13 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |->_)
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_x - gx) >= (0 : Int))) (PreH2 : ((a_y - gy) = (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |->_)
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_x - gx) < (0 : Int))) (PreH2 : ((a_y - gy) = (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |->_)
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_y - gy) ≠ (0 : Int))) (PreH2 : ((a_y - gy) <= (0 : Int))) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |->_)
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_y - gy) > (0 : Int))) (PreH2 : ((-10000) <= gx)) (PreH3 : (gx <= 10000)) (PreH4 : ((-10000) <= gy)) (PreH5 : (gy <= 10000)) (PreH6 : ((-10000) <= a_x)) (PreH7 : (a_x <= 10000)) (PreH8 : ((-10000) <= a_y)) (PreH9 : (a_y <= 10000)) (PreH10 : ((-10000) <= b_x)) (PreH11 : (b_x <= 10000)) (PreH12 : ((-10000) <= b_y)) (PreH13 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_x - gx) >= (0 : Int))) (PreH2 : ((a_y - gy) = (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_x - gx) < (0 : Int))) (PreH2 : ((a_y - gy) = (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((a_y - gy) ≠ (0 : Int))) (PreH2 : ((a_y - gy) <= (0 : Int))) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_y - gy) > (0 : Int))) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_x - gx) >= (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_x - gx) < (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_y - gy) ≠ (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) <= (0 : Int))) (PreH2 : ((a_y - gy) > (0 : Int))) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) <= (0 : Int))) (PreH2 : ((a_x - gx) >= (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) <= (0 : Int))) (PreH2 : ((a_x - gx) < (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) <= (0 : Int))) (PreH2 : ((a_y - gy) ≠ (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) = (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) = (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) = (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_x - gx) < (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) = (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_y - gy) ≠ (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) >= (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) >= (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) >= (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_x - gx) < (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_y - gy) ≠ (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_y - gy) > (0 : Int))) (PreH3 : ((-10000) <= gx)) (PreH4 : (gx <= 10000)) (PreH5 : ((-10000) <= gy)) (PreH6 : (gy <= 10000)) (PreH7 : ((-10000) <= a_x)) (PreH8 : (a_x <= 10000)) (PreH9 : ((-10000) <= a_y)) (PreH10 : (a_y <= 10000)) (PreH11 : ((-10000) <= b_x)) (PreH12 : (b_x <= 10000)) (PreH13 : ((-10000) <= b_y)) (PreH14 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_x - gx) >= (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) >= (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_x - gx) < (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_y - gy) ≠ (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_x - gx) >= (0 : Int))) (PreH3 : ((b_y - gy) = (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_y - gy) > (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_x - gx) >= (0 : Int))) (PreH3 : ((b_y - gy) = (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_x - gx) >= (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_x - gx) < (0 : Int))) (PreH3 : ((b_y - gy) = (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_x - gx) < (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_x - gx) < (0 : Int))) (PreH3 : ((b_y - gy) = (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_y - gy) ≠ (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH2 : ((b_x - gx) >= (0 : Int))) (PreH3 : ((b_y - gy) = (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_y - gy) > (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH2 : ((b_x - gx) >= (0 : Int))) (PreH3 : ((b_y - gy) = (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_x - gx) >= (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH2 : ((b_x - gx) < (0 : Int))) (PreH3 : ((b_y - gy) = (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_x - gx) < (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH2 : ((b_x - gx) < (0 : Int))) (PreH3 : ((b_y - gy) = (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_y - gy) ≠ (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) > (0 : Int))) (PreH4 : ((a_x - gx) >= (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) >= (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_x - gx) >= (0 : Int))) (PreH7 : ((a_y - gy) = (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) < (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_x - gx) < (0 : Int))) (PreH7 : ((a_y - gy) = (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) < (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) > (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_89 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) >= (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) > (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_90 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) < (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_91 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) ≠ (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_y - gy) ≠ (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_92 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) ≠ (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_93 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) < (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) < (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_94 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_95 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_96 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_x - gx) >= (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_97 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_y - gy) > (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_98 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_y - gy) > (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_99 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_x - gx) >= (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_100 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_101 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_102 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) < (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) < (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_103 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) ≠ (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_104 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) > (0 : Int))) (PreH6 : ((a_y - gy) > (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_105 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) > (0 : Int))) (PreH6 : ((a_x - gx) >= (0 : Int))) (PreH7 : ((a_y - gy) = (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_106 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) >= (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) > (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_107 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) >= (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_x - gx) >= (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_108 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) < (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_x - gx) < (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_109 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) ≠ (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) ≠ (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_110 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) ≠ (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) ≠ (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_111 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) < (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) < (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_112 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_113 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_114 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_115 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_116 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_117 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_118 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_119 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_120 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) < (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) < (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_121 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) ≠ (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) ≠ (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_122 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) > (0 : Int))) (PreH8 : ((a_y - gy) > (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_123 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) > (0 : Int))) (PreH8 : ((a_x - gx) >= (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_124 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) >= (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_125 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) >= (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_x - gx) >= (0 : Int))) (PreH11 : ((a_y - gy) = (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_126 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) < (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_x - gx) < (0 : Int))) (PreH11 : ((a_y - gy) = (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_127 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) ≠ (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) ≠ (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_128 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y >= b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_129 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_x - gx) >= (0 : Int))) (PreH9 : ((b_y - gy) = (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) > (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_130 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_x - gx) >= (0 : Int))) (PreH9 : ((b_y - gy) = (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_x - gx) >= (0 : Int))) (PreH12 : ((a_y - gy) = (0 : Int))) (PreH13 : ((a_y - gy) <= (0 : Int))) (PreH14 : ((-10000) <= gx)) (PreH15 : (gx <= 10000)) (PreH16 : ((-10000) <= gy)) (PreH17 : (gy <= 10000)) (PreH18 : ((-10000) <= a_x)) (PreH19 : (a_x <= 10000)) (PreH20 : ((-10000) <= a_y)) (PreH21 : (a_y <= 10000)) (PreH22 : ((-10000) <= b_x)) (PreH23 : (b_x <= 10000)) (PreH24 : ((-10000) <= b_y)) (PreH25 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_131 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_x - gx) < (0 : Int))) (PreH9 : ((b_y - gy) = (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_x - gx) < (0 : Int))) (PreH12 : ((a_y - gy) = (0 : Int))) (PreH13 : ((a_y - gy) <= (0 : Int))) (PreH14 : ((-10000) <= gx)) (PreH15 : (gx <= 10000)) (PreH16 : ((-10000) <= gy)) (PreH17 : (gy <= 10000)) (PreH18 : ((-10000) <= a_x)) (PreH19 : (a_x <= 10000)) (PreH20 : ((-10000) <= a_y)) (PreH21 : (a_y <= 10000)) (PreH22 : ((-10000) <= b_x)) (PreH23 : (b_x <= 10000)) (PreH24 : ((-10000) <= b_y)) (PreH25 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_132 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) ≠ (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) ≠ (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_133 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_134 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def cmp_polar_values_safety_wit_135 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_136 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_137 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) ≠ (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) ≠ (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_138 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_y - gy) > (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_139 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) >= (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_140 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) < (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) < (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ False ”

noncomputable def cmp_polar_values_safety_wit_141 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) > (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_142 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_y - gy) > (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_143 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) ≠ (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) ≠ (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cmp_polar_values_safety_wit_144 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) > (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_145 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) >= (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> (1))
  ** ((( &( "ah" ) )) # Int |-> (1))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_146 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) < (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) < (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_safety_wit_147 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) ≠ (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) ≠ (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  ((( &( "bh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ah" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "db" ) )) # Int |-> ((((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy)))))
  ** ((( &( "da" ) )) # Int |-> ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy)))))
  ** ((( &( "cr" ) )) # Int |-> ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx)))))
  ** ((( &( "bdy" ) )) # Int |-> ((b_y - gy)))
  ** ((( &( "bdx" ) )) # Int |-> ((b_x - gx)))
  ** ((( &( "ady" ) )) # Int |-> ((a_y - gy)))
  ** ((( &( "adx" ) )) # Int |-> ((a_x - gx)))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "a_x" ) )) # Int |-> (a_x))
  ** ((( &( "a_y" ) )) # Int |-> (a_y))
  ** ((( &( "b_x" ) )) # Int |-> (b_x))
  ** ((( &( "b_y" ) )) # Int |-> (b_y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cmp_polar_values_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) > (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) > (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) > (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int))

noncomputable def cmp_polar_values_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) >= (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) >= (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) >= (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int))

noncomputable def cmp_polar_values_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) < (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) < (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) < (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) < (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) < (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_x - gx) < (0 : Int))) (PreH13 : ((a_y - gy) = (0 : Int))) (PreH14 : ((a_y - gy) <= (0 : Int))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((-10000) <= a_x)) (PreH20 : (a_x <= 10000)) (PreH21 : ((-10000) <= a_y)) (PreH22 : (a_y <= 10000)) (PreH23 : ((-10000) <= b_x)) (PreH24 : (b_x <= 10000)) (PreH25 : ((-10000) <= b_y)) (PreH26 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int))

noncomputable def cmp_polar_values_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) ≠ (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) ≠ (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) ≠ (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) ≠ (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y <= b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) ≠ (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) ≠ (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (0 : Int))

noncomputable def cmp_polar_values_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) > (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) > (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) > (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_y - gy) > (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_y - gy) > (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_x - gx) >= (0 : Int))) (PreH10 : ((b_y - gy) = (0 : Int))) (PreH11 : ((b_y - gy) <= (0 : Int))) (PreH12 : ((a_y - gy) > (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) ≠ (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) ≠ (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) ≠ (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) ≠ (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y > b_y)) (PreH2 : (a_y >= b_y)) (PreH3 : (a_x <= b_x)) (PreH4 : (a_x >= b_x)) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH8 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH9 : ((b_y - gy) ≠ (0 : Int))) (PreH10 : ((b_y - gy) <= (0 : Int))) (PreH11 : ((a_y - gy) ≠ (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) > (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) ≠ (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) ≠ (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) ≠ (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) ≠ (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_y < b_y)) (PreH2 : (a_x <= b_x)) (PreH3 : (a_x >= b_x)) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH7 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH8 : ((b_y - gy) ≠ (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) ≠ (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) > (0 : Int))) (PreH8 : ((a_y - gy) > (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) > (0 : Int))) (PreH8 : ((a_y - gy) > (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) > (0 : Int))) (PreH8 : ((a_y - gy) > (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) > (0 : Int))) (PreH8 : ((a_x - gx) >= (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) > (0 : Int))) (PreH8 : ((a_x - gx) >= (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) > (0 : Int))) (PreH8 : ((a_x - gx) >= (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) >= (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) >= (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) >= (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_y - gy) > (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) >= (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_x - gx) >= (0 : Int))) (PreH11 : ((a_y - gy) = (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) >= (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_x - gx) >= (0 : Int))) (PreH11 : ((a_y - gy) = (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) >= (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_x - gx) >= (0 : Int))) (PreH11 : ((a_y - gy) = (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) < (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_x - gx) < (0 : Int))) (PreH11 : ((a_y - gy) = (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) < (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_x - gx) < (0 : Int))) (PreH11 : ((a_y - gy) = (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_x - gx) < (0 : Int))) (PreH8 : ((b_y - gy) = (0 : Int))) (PreH9 : ((b_y - gy) <= (0 : Int))) (PreH10 : ((a_x - gx) < (0 : Int))) (PreH11 : ((a_y - gy) = (0 : Int))) (PreH12 : ((a_y - gy) <= (0 : Int))) (PreH13 : ((-10000) <= gx)) (PreH14 : (gx <= 10000)) (PreH15 : ((-10000) <= gy)) (PreH16 : (gy <= 10000)) (PreH17 : ((-10000) <= a_x)) (PreH18 : (a_x <= 10000)) (PreH19 : ((-10000) <= a_y)) (PreH20 : (a_y <= 10000)) (PreH21 : ((-10000) <= b_x)) (PreH22 : (b_x <= 10000)) (PreH23 : ((-10000) <= b_y)) (PreH24 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) ≠ (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) ≠ (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) ≠ (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) ≠ (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x > b_x)) (PreH2 : (a_x >= b_x)) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH6 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH7 : ((b_y - gy) ≠ (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) ≠ (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) > (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_y - gy) > (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) >= (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) >= (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) < (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) < (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) < (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) < (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_21_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_x - gx) < (0 : Int))) (PreH7 : ((b_y - gy) = (0 : Int))) (PreH8 : ((b_y - gy) <= (0 : Int))) (PreH9 : ((a_x - gx) < (0 : Int))) (PreH10 : ((a_y - gy) = (0 : Int))) (PreH11 : ((a_y - gy) <= (0 : Int))) (PreH12 : ((-10000) <= gx)) (PreH13 : (gx <= 10000)) (PreH14 : ((-10000) <= gy)) (PreH15 : (gy <= 10000)) (PreH16 : ((-10000) <= a_x)) (PreH17 : (a_x <= 10000)) (PreH18 : ((-10000) <= a_y)) (PreH19 : (a_y <= 10000)) (PreH20 : ((-10000) <= b_x)) (PreH21 : (b_x <= 10000)) (PreH22 : ((-10000) <= b_y)) (PreH23 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) ≠ (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) ≠ (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) ≠ (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) ≠ (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : (a_x < b_x)) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) <= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH5 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH6 : ((b_y - gy) ≠ (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) ≠ (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) > (0 : Int))) (PreH6 : ((a_y - gy) > (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) > (0 : Int))) (PreH6 : ((a_y - gy) > (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) > (0 : Int))) (PreH6 : ((a_y - gy) > (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) > (0 : Int))) (PreH6 : ((a_x - gx) >= (0 : Int))) (PreH7 : ((a_y - gy) = (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) > (0 : Int))) (PreH6 : ((a_x - gx) >= (0 : Int))) (PreH7 : ((a_y - gy) = (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) > (0 : Int))) (PreH6 : ((a_x - gx) >= (0 : Int))) (PreH7 : ((a_y - gy) = (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) >= (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) > (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) >= (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) > (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) >= (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_y - gy) > (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) >= (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_x - gx) >= (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) >= (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_x - gx) >= (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) >= (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_x - gx) >= (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) < (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_x - gx) < (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) < (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_x - gx) < (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_x - gx) < (0 : Int))) (PreH6 : ((b_y - gy) = (0 : Int))) (PreH7 : ((b_y - gy) <= (0 : Int))) (PreH8 : ((a_x - gx) < (0 : Int))) (PreH9 : ((a_y - gy) = (0 : Int))) (PreH10 : ((a_y - gy) <= (0 : Int))) (PreH11 : ((-10000) <= gx)) (PreH12 : (gx <= 10000)) (PreH13 : ((-10000) <= gy)) (PreH14 : (gy <= 10000)) (PreH15 : ((-10000) <= a_x)) (PreH16 : (a_x <= 10000)) (PreH17 : ((-10000) <= a_y)) (PreH18 : (a_y <= 10000)) (PreH19 : ((-10000) <= b_x)) (PreH20 : (b_x <= 10000)) (PreH21 : ((-10000) <= b_y)) (PreH22 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) ≠ (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) ≠ (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) ≠ (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) ≠ (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) > (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) >= (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH4 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH5 : ((b_y - gy) ≠ (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) ≠ (0 : Int))) (PreH8 : ((a_y - gy) <= (0 : Int))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((-10000) <= a_x)) (PreH14 : (a_x <= 10000)) (PreH15 : ((-10000) <= a_y)) (PreH16 : (a_y <= 10000)) (PreH17 : ((-10000) <= b_x)) (PreH18 : (b_x <= 10000)) (PreH19 : ((-10000) <= b_y)) (PreH20 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_y - gy) > (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_y - gy) > (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_y - gy) > (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_x - gx) >= (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_x - gx) >= (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) > (0 : Int))) (PreH5 : ((a_x - gx) >= (0 : Int))) (PreH6 : ((a_y - gy) = (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_31_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_y - gy) > (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) >= (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) >= (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) < (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) < (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) < (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) < (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_33_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_x - gx) < (0 : Int))) (PreH5 : ((b_y - gy) = (0 : Int))) (PreH6 : ((b_y - gy) <= (0 : Int))) (PreH7 : ((a_x - gx) < (0 : Int))) (PreH8 : ((a_y - gy) = (0 : Int))) (PreH9 : ((a_y - gy) <= (0 : Int))) (PreH10 : ((-10000) <= gx)) (PreH11 : (gx <= 10000)) (PreH12 : ((-10000) <= gy)) (PreH13 : (gy <= 10000)) (PreH14 : ((-10000) <= a_x)) (PreH15 : (a_x <= 10000)) (PreH16 : ((-10000) <= a_y)) (PreH17 : (a_y <= 10000)) (PreH18 : ((-10000) <= b_x)) (PreH19 : (b_x <= 10000)) (PreH20 : ((-10000) <= b_y)) (PreH21 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) ≠ (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) ≠ (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_34_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (a_x - gx)) + ((a_y - gy) * (a_y - gy))) < (((b_x - gx) * (b_x - gx)) + ((b_y - gy) * (b_y - gy))))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) >= (0 : Int))) (PreH3 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH4 : ((b_y - gy) ≠ (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) > (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) > (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_35_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) > (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) >= (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) > (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) >= (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) > (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_36_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) >= (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) > (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) < (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) < (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_37_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_x - gx) < (0 : Int))) (PreH4 : ((b_y - gy) = (0 : Int))) (PreH5 : ((b_y - gy) <= (0 : Int))) (PreH6 : ((a_y - gy) ≠ (0 : Int))) (PreH7 : ((a_y - gy) <= (0 : Int))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((-10000) <= a_x)) (PreH13 : (a_x <= 10000)) (PreH14 : ((-10000) <= a_y)) (PreH15 : (a_y <= 10000)) (PreH16 : ((-10000) <= b_x)) (PreH17 : (b_x <= 10000)) (PreH18 : ((-10000) <= b_y)) (PreH19 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) ≠ (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_y - gy) ≠ (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) ≠ (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_y - gy) ≠ (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_38_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) < (0 : Int))) (PreH2 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) <= (0 : Int))) (PreH3 : ((b_y - gy) ≠ (0 : Int))) (PreH4 : ((b_y - gy) <= (0 : Int))) (PreH5 : ((a_y - gy) ≠ (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_39_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_40_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) > (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_41_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_42_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((((a_x - gx) * (b_y - gy)) - ((a_y - gy) * (b_x - gx))) > (0 : Int))) (PreH2 : ((b_y - gy) ≠ (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_x - gx) < (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_x - gx) < (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_43_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_x - gx) < (0 : Int))) (PreH3 : ((a_y - gy) = (0 : Int))) (PreH4 : ((a_y - gy) <= (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_y - gy) ≠ (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_y - gy) ≠ (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_44_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) > (0 : Int))) (PreH2 : ((a_y - gy) ≠ (0 : Int))) (PreH3 : ((a_y - gy) <= (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_45_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) < (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_46_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) >= (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) ≠ (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) 1)

noncomputable def cmp_polar_values_return_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_47_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_y - gy) > (0 : Int))) (PreH5 : ((-10000) <= gx)) (PreH6 : (gx <= 10000)) (PreH7 : ((-10000) <= gy)) (PreH8 : (gy <= 10000)) (PreH9 : ((-10000) <= a_x)) (PreH10 : (a_x <= 10000)) (PreH11 : ((-10000) <= a_y)) (PreH12 : (a_y <= 10000)) (PreH13 : ((-10000) <= b_x)) (PreH14 : (b_x <= 10000)) (PreH15 : ((-10000) <= b_y)) (PreH16 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) >= (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) >= (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_48_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_x - gx) < (0 : Int))) (PreH2 : ((b_y - gy) = (0 : Int))) (PreH3 : ((b_y - gy) <= (0 : Int))) (PreH4 : ((a_x - gx) >= (0 : Int))) (PreH5 : ((a_y - gy) = (0 : Int))) (PreH6 : ((a_y - gy) <= (0 : Int))) (PreH7 : ((-10000) <= gx)) (PreH8 : (gx <= 10000)) (PreH9 : ((-10000) <= gy)) (PreH10 : (gy <= 10000)) (PreH11 : ((-10000) <= a_x)) (PreH12 : (a_x <= 10000)) (PreH13 : ((-10000) <= a_y)) (PreH14 : (a_y <= 10000)) (PreH15 : ((-10000) <= b_x)) (PreH16 : (b_x <= 10000)) (PreH17 : ((-10000) <= b_y)) (PreH18 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_49_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_y - gy) > (0 : Int))) (PreH4 : ((-10000) <= gx)) (PreH5 : (gx <= 10000)) (PreH6 : ((-10000) <= gy)) (PreH7 : (gy <= 10000)) (PreH8 : ((-10000) <= a_x)) (PreH9 : (a_x <= 10000)) (PreH10 : ((-10000) <= a_y)) (PreH11 : (a_y <= 10000)) (PreH12 : ((-10000) <= b_x)) (PreH13 : (b_x <= 10000)) (PreH14 : ((-10000) <= b_y)) (PreH15 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def cmp_polar_values_return_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
) ∨
(
forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  TT && emp 
|--
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1)) ”
  &&  emp
)

noncomputable def cmp_polar_values_return_wit_50_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (gx : Int) (gy : Int) (a_x : Int) (a_y : Int) (b_x : Int) (b_y : Int) ,
forall (PreH1 : ((b_y - gy) ≠ (0 : Int))) (PreH2 : ((b_y - gy) <= (0 : Int))) (PreH3 : ((a_x - gx) >= (0 : Int))) (PreH4 : ((a_y - gy) = (0 : Int))) (PreH5 : ((a_y - gy) <= (0 : Int))) (PreH6 : ((-10000) <= gx)) (PreH7 : (gx <= 10000)) (PreH8 : ((-10000) <= gy)) (PreH9 : (gy <= 10000)) (PreH10 : ((-10000) <= a_x)) (PreH11 : (a_x <= 10000)) (PreH12 : ((-10000) <= a_y)) (PreH13 : (a_y <= 10000)) (PreH14 : ((-10000) <= b_x)) (PreH15 : (b_x <= 10000)) (PreH16 : ((-10000) <= b_y)) (PreH17 : (b_y <= 10000)) ,
  (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) (-1))

noncomputable def swap_points_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  ((( &( "tmp_x" ) )) # Int |->_)
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coords (2 * n) flat)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def swap_points_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  ((( &( "tmp_x" ) )) # Int |->_)
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full coords (2 * n) flat)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_points_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  ((( &( "tmp_y" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def swap_points_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  ((( &( "tmp_y" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def swap_points_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  ((( &( "tmp_y" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_points_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  ((( &( "tmp_y" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def swap_points_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) flat)
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def swap_points_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) flat)
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_points_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) flat)
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def swap_points_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) flat)
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_points_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def swap_points_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def swap_points_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_points_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def swap_points_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((2 * j) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * j) + 1)) ”

noncomputable def swap_points_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def swap_points_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_points_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def swap_points_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def swap_points_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_points_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((2 * j) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * j) + 1)) ”

noncomputable def swap_points_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def swap_points_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_points_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
  ** ((( &( "tmp_y" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_x" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def swap_points_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) (((2 * j) + 1)) ((Znth ((2 * i) + 1) flat (0 : Int))) (((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))))
|--
  “ (FlatPoints (point_swap_flat (flat) (i) (j)) (point_swap_points (pts_l) (i) (j))) ” &&
  “ (PointPermutation pts_l (point_swap_points (pts_l) (i) (j))) ”
  &&  (intArray.full coords (2 * n) (point_swap_flat (flat) (i) (j)))
) ∨
(
forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  TT && emp 
|--
  “ (PointPermutation pts_l (point_swap_points (pts_l) (i) (j))) ” &&
  “ (FlatPoints (point_swap_flat (flat) (i) (j)) (point_swap_points (pts_l) (i) (j))) ” &&
  “ (((@replace_Znth Int) (((2 * j) + 1)) ((Znth ((2 * i) + 1) flat (0 : Int))) (((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))) = (point_swap_flat (flat) (i) (j))) ”
  &&  emp
)

noncomputable def swap_points_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (PointPermutation pts_l (point_swap_points (pts_l) (i) (j)))

noncomputable def swap_points_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (FlatPoints (point_swap_flat (flat) (i) (j)) (point_swap_points (pts_l) (i) (j)))

noncomputable def swap_points_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (((@replace_Znth Int) (((2 * j) + 1)) ((Znth ((2 * i) + 1) flat (0 : Int))) (((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))) = (point_swap_flat (flat) (i) (j)))

noncomputable def swap_points_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) flat)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (((coords + ((2 * i) * sizeof(INT)))) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** (intArray.missing_i coords (2 * i) (0 : Int) (2 * n) flat)

noncomputable def swap_points_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) flat)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (((coords + (((2 * i) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** (intArray.missing_i coords ((2 * i) + 1) (0 : Int) (2 * n) flat)

noncomputable def swap_points_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) flat)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (((coords + ((2 * j) * sizeof(INT)))) # Int |-> ((Znth (2 * j) flat (0 : Int))))
  ** (intArray.missing_i coords (2 * j) (0 : Int) (2 * n) flat)

noncomputable def swap_points_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) flat)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (((coords + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i coords (2 * i) (0 : Int) (2 * n) flat)

noncomputable def swap_points_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (((coords + (((2 * j) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))))
  ** (intArray.missing_i coords ((2 * j) + 1) (0 : Int) (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))

noncomputable def swap_points_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (((coords + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i coords ((2 * i) + 1) (0 : Int) (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))

noncomputable def swap_points_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (((coords + ((2 * j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i coords (2 * j) (0 : Int) (2 * n) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))

noncomputable def swap_points_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : (((@Zlength point) (pts_l)) = n)) (PreH8 : (FlatPoints flat pts_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))) ,
  (intArray.full coords (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (((coords + (((2 * j) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i coords ((2 * j) + 1) (0 : Int) (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))

noncomputable def partition_points_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "pivot_x" ) )) # Int |->_)
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** (intArray.full coords (2 * n) flat)
|--
  “ ((2 * high) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * high)) ”

noncomputable def partition_points_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "pivot_x" ) )) # Int |->_)
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** (intArray.full coords (2 * n) flat)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def partition_points_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "pivot_y" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "pivot_x" ) )) # Int |-> ((Znth (2 * high) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (((2 * high) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * high) + 1)) ”

noncomputable def partition_points_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "pivot_y" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "pivot_x" ) )) # Int |-> ((Znth (2 * high) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((2 * high) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * high)) ”

noncomputable def partition_points_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "pivot_y" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "pivot_x" ) )) # Int |-> ((Znth (2 * high) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def partition_points_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "pivot_y" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "pivot_x" ) )) # Int |-> ((Znth (2 * high) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_points_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "pivot_y" ) )) # Int |-> ((Znth ((2 * high) + 1) flat (0 : Int))))
  ** ((( &( "pivot_x" ) )) # Int |-> ((Znth (2 * high) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((low - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (low - 1)) ”

noncomputable def partition_points_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat)
  ** ((( &( "pivot_y" ) )) # Int |-> ((Znth ((2 * high) + 1) flat (0 : Int))))
  ** ((( &( "pivot_x" ) )) # Int |-> ((Znth (2 * high) flat (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_points_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "ax" ) )) # Int |->_)
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
  ** (intArray.full coords (2 * n) flat_cur)
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def partition_points_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "ax" ) )) # Int |->_)
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
  ** (intArray.full coords (2 * n) flat_cur)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def partition_points_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "ay" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (((2 * j) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * j) + 1)) ”

noncomputable def partition_points_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "ay" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def partition_points_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "ay" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def partition_points_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "ay" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_points_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH2 : (j < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (((@Zlength point) (pts_l)) = n)) (PreH12 : (((@Zlength point) (pts_cur)) = n)) (PreH13 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH14 : (FlatPoints flat_cur pts_cur)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |-> (retval))
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def partition_points_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |-> (retval))
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_points_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |-> (retval))
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_points_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) (point_swap_flat (flat_cur) ((i + 1)) (j)))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partition_points_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) (point_swap_flat (flat_cur) ((i + 1)) (j)))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_points_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partition_points_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_points_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
  ** (intArray.full coords (2 * n) flat_cur)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_points_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
  ** (intArray.full coords (2 * n) flat_cur)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_points_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (high)) (point_swap_points (pts_cur) ((i + 1)) (high)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (high)))) (PreH3 : (j >= high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) (point_swap_flat (flat_cur) ((i + 1)) (high)))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_points_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (high)) (point_swap_points (pts_cur) ((i + 1)) (high)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (high)))) (PreH3 : (j >= high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) (point_swap_flat (flat_cur) ((i + 1)) (high)))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_points_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat)
|--
  EX flat_cur : (List Int), EX pts_cur : (List point),
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((low - 1) <= (low - 1)) ” &&
  “ ((low - 1) < low) ” &&
  “ (low <= high) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (((@Zlength point) (pts_cur)) = n) ” &&
  “ ((mk_point ((Znth (2 * high) flat (0 : Int))) ((Znth ((2 * high) + 1) flat (0 : Int)))) = ((@Znth point) (high) (pts_cur) (default_point))) ” &&
  “ (FlatPoints flat_cur pts_cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point ((Znth (2 * high) flat (0 : Int))) ((Znth ((2 * high) + 1) flat (0 : Int)))) (low - 1) low) ”
  &&  (intArray.full coords (2 * n) flat_cur)
) ∨
(
forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  TT && emp 
|--
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point ((Znth (2 * high) flat (0 : Int))) ((Znth ((2 * high) + 1) flat (0 : Int)))) (low - 1) low) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((mk_point ((Znth (2 * high) flat (0 : Int))) ((Znth ((2 * high) + 1) flat (0 : Int)))) = ((@Znth point) (high) (pts_l) (default_point))) ”
  &&  emp
)

noncomputable def partition_points_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point ((Znth (2 * high) flat (0 : Int))) ((Znth ((2 * high) + 1) flat (0 : Int)))) (low - 1) low)

noncomputable def partition_points_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))

noncomputable def partition_points_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))

noncomputable def partition_points_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))

noncomputable def partition_points_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))

noncomputable def partition_points_entail_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((mk_point ((Znth (2 * high) flat (0 : Int))) ((Znth ((2 * high) + 1) flat (0 : Int)))) = ((@Znth point) (high) (pts_l) (default_point)))

noncomputable def partition_points_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) (point_swap_flat (flat_cur) ((i + 1)) (j)))
|--
  EX flat_cur_2 : (List Int), EX pts_cur_2 : (List point),
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((low - 1) <= (i + 1)) ” &&
  “ ((i + 1) < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (((@Zlength point) (pts_cur_2)) = n) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur_2) (default_point))) ” &&
  “ (FlatPoints flat_cur_2 pts_cur_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur_2)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur_2)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur_2)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur_2)))) ” &&
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur_2 low high (mk_point (pivot_x) (pivot_y)) (i + 1) (j + 1)) ”
  &&  (intArray.full coords (2 * n) flat_cur_2)
) ∨
(
forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  TT && emp 
|--
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point (pivot_x) (pivot_y)) (i + 1) (j + 1)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) pts_l) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_l) (default_point))) ”
  &&  emp
)

noncomputable def partition_points_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point (pivot_x) (pivot_y)) (i + 1) (j + 1))

noncomputable def partition_points_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))

noncomputable def partition_points_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))

noncomputable def partition_points_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))

noncomputable def partition_points_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))

noncomputable def partition_points_entail_wit_2_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))

noncomputable def partition_points_entail_wit_2_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))

noncomputable def partition_points_entail_wit_2_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))

noncomputable def partition_points_entail_wit_2_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))

noncomputable def partition_points_entail_wit_2_1_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) pts_l)

noncomputable def partition_points_entail_wit_2_1_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (j)) (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (j)))) (PreH3 : (retval <= (0 : Int))) (PreH4 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH5 : (j < high)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((low - 1) <= i)) (PreH12 : (i < j)) (PreH13 : (j <= high)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (((@Zlength point) (pts_cur)) = n)) (PreH16 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH17 : (FlatPoints flat_cur pts_cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH26 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_l) (default_point)))

noncomputable def partition_points_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) flat_cur)
|--
  EX flat_cur_2 : (List Int), EX pts_cur_2 : (List point),
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (((@Zlength point) (pts_cur_2)) = n) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur_2) (default_point))) ” &&
  “ (FlatPoints flat_cur_2 pts_cur_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur_2)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur_2)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur_2)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur_2)))) ” &&
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur_2 low high (mk_point (pivot_x) (pivot_y)) i (j + 1)) ”
  &&  (intArray.full coords (2 * n) flat_cur_2)
) ∨
(
forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  TT && emp 
|--
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point (pivot_x) (pivot_y)) i (j + 1)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ (FlatPoints flat_cur pts_l) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_l) (default_point))) ”
  &&  emp
)

noncomputable def partition_points_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_l low high (mk_point (pivot_x) (pivot_y)) i (j + 1))

noncomputable def partition_points_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))

noncomputable def partition_points_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))

noncomputable def partition_points_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))

noncomputable def partition_points_entail_wit_2_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))

noncomputable def partition_points_entail_wit_2_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l)))

noncomputable def partition_points_entail_wit_2_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l)))

noncomputable def partition_points_entail_wit_2_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l)))

noncomputable def partition_points_entail_wit_2_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l)))

noncomputable def partition_points_entail_wit_2_2_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (FlatPoints flat_cur pts_l)

noncomputable def partition_points_entail_wit_2_2_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_l) (default_point)))

noncomputable def partition_points_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (high)) (point_swap_points (pts_cur) ((i + 1)) (high)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (high)))) (PreH3 : (j >= high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) (point_swap_flat (flat_cur) ((i + 1)) (high)))
|--
  EX flat_out : (List Int), EX pts_out : (List point),
  “ (low <= (i + 1)) ” &&
  “ ((i + 1) <= high) ” &&
  “ (FlatPoints flat_out pts_out) ” &&
  “ (PointPermutation pts_l pts_out) ” &&
  “ (PointSameOutsideRange pts_l pts_out low high) ” &&
  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out low high (i + 1)) ”
  &&  (intArray.full coords (2 * n) flat_out)
) ∨
(
forall (pts_l : (List point)) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (high)) (point_swap_points (pts_cur) ((i + 1)) (high)))) (PreH2 : (PointPermutation pts_cur (point_swap_points (pts_cur) ((i + 1)) (high)))) (PreH3 : (j >= high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  TT && emp 
|--
  EX pts_out : (List point),
  “ (low <= (i + 1)) ” &&
  “ ((i + 1) <= high) ” &&
  “ (FlatPoints (point_swap_flat (flat_cur) ((i + 1)) (high)) pts_out) ” &&
  “ (PointPermutation pts_l pts_out) ” &&
  “ (PointSameOutsideRange pts_l pts_out low high) ” &&
  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out low high (i + 1)) ”
  &&  emp
)

noncomputable def partition_points_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat)
|--
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (((coords + ((2 * high) * sizeof(INT)))) # Int |-> ((Znth (2 * high) flat (0 : Int))))
  ** (intArray.missing_i coords (2 * high) (0 : Int) (2 * n) flat)

noncomputable def partition_points_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : (((@Zlength point) (pts_l)) = n)) (PreH7 : (FlatPoints flat pts_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat)
|--
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (((coords + (((2 * high) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * high) + 1) flat (0 : Int))))
  ** (intArray.missing_i coords ((2 * high) + 1) (0 : Int) (2 * n) flat)

noncomputable def partition_points_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) flat_cur)
|--
  “ (j < high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (((@Zlength point) (pts_cur)) = n) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ” &&
  “ (FlatPoints flat_cur pts_cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j) ”
  &&  (((coords + ((2 * j) * sizeof(INT)))) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** (intArray.missing_i coords (2 * j) (0 : Int) (2 * n) flat_cur)

noncomputable def partition_points_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) flat_cur)
|--
  “ (j < high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (((@Zlength point) (pts_cur)) = n) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ” &&
  “ (FlatPoints flat_cur pts_cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j) ”
  &&  (((coords + (((2 * j) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** (intArray.missing_i coords ((2 * j) + 1) (0 : Int) (2 * n) flat_cur)

noncomputable def partition_points_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (pivot_y <= 10000) ” &&
  “ ((-10000) <= pivot_y) ” &&
  “ (pivot_x <= 10000) ” &&
  “ ((-10000) <= pivot_x) ” &&
  “ ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= 10000) ” &&
  “ ((-10000) <= (Znth ((2 * j) + 1) flat_cur (0 : Int))) ” &&
  “ ((Znth (2 * j) flat_cur (0 : Int)) <= 10000) ” &&
  “ ((-10000) <= (Znth (2 * j) flat_cur (0 : Int))) ” &&
  “ (gy <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gx) ”
) ∨
(
forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((-10000) <= (Znth (2 * j) flat_cur (0 : Int))) ” &&
  “ ((Znth (2 * j) flat_cur (0 : Int)) <= 10000) ” &&
  “ ((-10000) <= (Znth ((2 * j) + 1) flat_cur (0 : Int))) ” &&
  “ ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= 10000) ” &&
  “ ((-10000) <= pivot_x) ” &&
  “ (pivot_x <= 10000) ” &&
  “ ((-10000) <= pivot_y) ” &&
  “ (pivot_y <= 10000) ”
)

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((-10000) <= gx) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (gx <= 10000) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((-10000) <= gy) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (gy <= 10000) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((-10000) <= (Znth (2 * j) flat_cur (0 : Int))) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((Znth (2 * j) flat_cur (0 : Int)) <= 10000) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((-10000) <= (Znth ((2 * j) + 1) flat_cur (0 : Int))) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= 10000) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((-10000) <= pivot_x) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (pivot_x <= 10000) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ ((-10000) <= pivot_y) ”

noncomputable def partition_points_partial_solve_wit_5_pure_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (pivot_x <= INT_MAX)) (PreH2 : (pivot_y <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (gy <= INT_MAX)) (PreH6 : (gx <= INT_MAX)) (PreH7 : (high <= INT_MAX)) (PreH8 : (low <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Znth (2 * j) flat_cur (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= INT_MAX)) (PreH12 : (pivot_x >= INT_MIN)) (PreH13 : (pivot_y >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (gy >= INT_MIN)) (PreH17 : (gx >= INT_MIN)) (PreH18 : (high >= INT_MIN)) (PreH19 : (low >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Znth (2 * j) flat_cur (0 : Int)) >= INT_MIN)) (PreH22 : ((Znth ((2 * j) + 1) flat_cur (0 : Int)) >= INT_MIN)) (PreH23 : (j < high)) (PreH24 : ((0 : Int) <= low)) (PreH25 : (low <= high)) (PreH26 : (high < n)) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 50000)) (PreH29 : ((low - 1) <= i)) (PreH30 : (i < j)) (PreH31 : (j <= high)) (PreH32 : (((@Zlength point) (pts_l)) = n)) (PreH33 : (((@Zlength point) (pts_cur)) = n)) (PreH34 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH35 : (FlatPoints flat_cur pts_cur)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH44 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  ((( &( "c" ) )) # Int |->_)
  ** (intArray.full coords (2 * n) flat_cur)
  ** ((( &( "ay" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "ax" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "pivot_y" ) )) # Int |-> (pivot_y))
  ** ((( &( "pivot_x" ) )) # Int |-> (pivot_x))
|--
  “ (pivot_y <= 10000) ”

noncomputable def partition_points_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j < high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) flat_cur)
|--
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((-10000) <= (Znth (2 * j) flat_cur (0 : Int))) ” &&
  “ ((Znth (2 * j) flat_cur (0 : Int)) <= 10000) ” &&
  “ ((-10000) <= (Znth ((2 * j) + 1) flat_cur (0 : Int))) ” &&
  “ ((Znth ((2 * j) + 1) flat_cur (0 : Int)) <= 10000) ” &&
  “ ((-10000) <= pivot_x) ” &&
  “ (pivot_x <= 10000) ” &&
  “ ((-10000) <= pivot_y) ” &&
  “ (pivot_y <= 10000) ” &&
  “ (j < high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (((@Zlength point) (pts_cur)) = n) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ” &&
  “ (FlatPoints flat_cur pts_cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j) ”
  &&  (intArray.full coords (2 * n) flat_cur)

noncomputable def partition_points_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  partition_points_partial_solve_wit_5_pure (programVariables := programVariables) -> partition_points_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def partition_points_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval)) (PreH3 : (j < high)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((low - 1) <= i)) (PreH10 : (i < j)) (PreH11 : (j <= high)) (PreH12 : (((@Zlength point) (pts_l)) = n)) (PreH13 : (((@Zlength point) (pts_cur)) = n)) (PreH14 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH15 : (FlatPoints flat_cur pts_cur)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH24 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) flat_cur)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_cur)) = n) ” &&
  “ (FlatPoints flat_cur pts_cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ (retval <= (0 : Int)) ” &&
  “ (PolarCmpResult (mk_point (gx) (gy)) (mk_point ((Znth (2 * j) flat_cur (0 : Int))) ((Znth ((2 * j) + 1) flat_cur (0 : Int)))) (mk_point (pivot_x) (pivot_y)) retval) ” &&
  “ (j < high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (((@Zlength point) (pts_cur)) = n) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ” &&
  “ (FlatPoints flat_cur pts_cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j) ”
  &&  (intArray.full coords (2 * n) flat_cur)

noncomputable def partition_points_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pts_l : (List point)) (coords : Int) (n : Int) (low : Int) (high : Int) (gx : Int) (gy : Int) (flat_cur : (List Int)) (pts_cur : (List point)) (i : Int) (j : Int) (pivot_y : Int) (pivot_x : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (((@Zlength point) (pts_l)) = n)) (PreH11 : (((@Zlength point) (pts_cur)) = n)) (PreH12 : ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point)))) (PreH13 : (FlatPoints flat_cur pts_cur)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur))))) (PreH22 : (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j)) ,
  (intArray.full coords (2 * n) flat_cur)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_cur)) = n) ” &&
  “ (FlatPoints flat_cur pts_cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ (j >= high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (((@Zlength point) (pts_cur)) = n) ” &&
  “ ((mk_point (pivot_x) (pivot_y)) = ((@Znth point) (high) (pts_cur) (default_point))) ” &&
  “ (FlatPoints flat_cur pts_cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_cur)))) ” &&
  “ (PointPartitionScanInv (mk_point (gx) (gy)) pts_l pts_cur low high (mk_point (pivot_x) (pivot_y)) i j) ”
  &&  (intArray.full coords (2 * n) flat_cur)

noncomputable def quicksort_points_range_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (FlatPoints flat_out pts_out)) (PreH5 : (PointPermutation pts_l pts_out)) (PreH6 : (PointSameOutsideRange pts_l pts_out left right)) (PreH7 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 50000)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < right)) (PreH12 : (right < n)) (PreH13 : (PointFlatModel flat)) (PreH14 : (((@Zlength Int) (flat)) = (2 * n))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH21 : (((@Zlength point) (pts_l)) = n)) (PreH22 : (FlatPoints flat pts_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((retval - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - 1)) ”

noncomputable def quicksort_points_range_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (FlatPoints flat_out pts_out)) (PreH5 : (PointPermutation pts_l pts_out)) (PreH6 : (PointSameOutsideRange pts_l pts_out left right)) (PreH7 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 50000)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < right)) (PreH12 : (right < n)) (PreH13 : (PointFlatModel flat)) (PreH14 : (((@Zlength Int) (flat)) = (2 * n))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH21 : (((@Zlength point) (pts_l)) = n)) (PreH22 : (FlatPoints flat pts_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_points_range_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out)) (PreH6 : (PointPermutation pts_l pts_out)) (PreH7 : (PointSameOutsideRange pts_l pts_out left right)) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat)) (PreH15 : (((@Zlength Int) (flat)) = (2 * n))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ False ”

noncomputable def quicksort_points_range_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (retval < right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2)) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out)) (PreH8 : (PointPermutation pts_l pts_out)) (PreH9 : (PointSameOutsideRange pts_l pts_out left right)) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat)) (PreH17 : (((@Zlength Int) (flat)) = (2 * n))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quicksort_points_range_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (retval < right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2)) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out)) (PreH8 : (PointPermutation pts_l pts_out)) (PreH9 : (PointSameOutsideRange pts_l pts_out left right)) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat)) (PreH17 : (((@Zlength Int) (flat)) = (2 * n))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_points_range_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out)) (PreH6 : (PointPermutation pts_l pts_out)) (PreH7 : (PointSameOutsideRange pts_l pts_out left right)) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat)) (PreH15 : (((@Zlength Int) (flat)) = (2 * n))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quicksort_points_range_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out)) (PreH6 : (PointPermutation pts_l pts_out)) (PreH7 : (PointSameOutsideRange pts_l pts_out left right)) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat)) (PreH15 : (((@Zlength Int) (flat)) = (2 * n))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_points_range_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (PointFlatModel flat)) (PreH8 : (((@Zlength Int) (flat)) = (2 * n))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) ,
  (intArray.full coords (2 * n) flat)
|--
  EX pts_l : (List point),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right < n) ” &&
  “ (PointFlatModel flat) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (intArray.full coords (2 * n) flat)
) ∨
(
forall (flat : (List Int)) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (PointFlatModel flat)) (PreH8 : (((@Zlength Int) (flat)) = (2 * n))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) ,
  TT && emp 
|--
  EX pts_l : (List point),
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  emp
)

noncomputable def quicksort_points_range_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) (flat_out_3 : (List Int)) (pts_out_3 : (List point)) ,
forall (PreH1 : (FlatPoints flat_out_3 pts_out_3)) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out_2 pts_out_3 (retval + 1) right)) (PreH3 : (retval < right)) (PreH4 : (FlatPoints flat_out_2 pts_out_2)) (PreH5 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH6 : (retval > left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (FlatPoints flat_out pts_out)) (PreH10 : (PointPermutation pts_l pts_out)) (PreH11 : (PointSameOutsideRange pts_l pts_out left right)) (PreH12 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 50000)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left < right)) (PreH17 : (right < n)) (PreH18 : (PointFlatModel flat)) (PreH19 : (((@Zlength Int) (flat)) = (2 * n))) (PreH20 : ((-10000) <= gx)) (PreH21 : (gx <= 10000)) (PreH22 : ((-10000) <= gy)) (PreH23 : (gy <= 10000)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH26 : (((@Zlength point) (pts_l)) = n)) (PreH27 : (FlatPoints flat pts_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_3)
|--
  EX flat_out_4 : (List Int), EX pts_out_4 : (List point),
  “ (FlatPoints flat_out_4 pts_out_4) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_4 left right) ”
  &&  (intArray.full coords (2 * n) flat_out_4)
) ∨
(
forall (flat : (List Int)) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) (flat_out_3 : (List Int)) (pts_out_3 : (List point)) ,
forall (PreH1 : (FlatPoints flat_out_3 pts_out_3)) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out_2 pts_out_3 (retval + 1) right)) (PreH3 : (retval < right)) (PreH4 : (FlatPoints flat_out_2 pts_out_2)) (PreH5 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH6 : (retval > left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (FlatPoints flat_out pts_out)) (PreH10 : (PointPermutation pts_l pts_out)) (PreH11 : (PointSameOutsideRange pts_l pts_out left right)) (PreH12 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 50000)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left < right)) (PreH17 : (right < n)) (PreH18 : (PointFlatModel flat)) (PreH19 : (((@Zlength Int) (flat)) = (2 * n))) (PreH20 : ((-10000) <= gx)) (PreH21 : (gx <= 10000)) (PreH22 : ((-10000) <= gy)) (PreH23 : (gy <= 10000)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH26 : (((@Zlength point) (pts_l)) = n)) (PreH27 : (FlatPoints flat pts_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  TT && emp 
|--
  EX pts_out_4 : (List point),
  “ (FlatPoints flat_out_3 pts_out_4) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_4 left right) ”
  &&  emp
)

noncomputable def quicksort_points_range_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (FlatPoints flat_out_2 pts_out_2)) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 (retval + 1) right)) (PreH3 : (retval < right)) (PreH4 : (retval <= left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out)) (PreH8 : (PointPermutation pts_l pts_out)) (PreH9 : (PointSameOutsideRange pts_l pts_out left right)) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat)) (PreH17 : (((@Zlength Int) (flat)) = (2 * n))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
|--
  EX flat_out_3 : (List Int), EX pts_out_3 : (List point),
  “ (FlatPoints flat_out_3 pts_out_3) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_3 left right) ”
  &&  (intArray.full coords (2 * n) flat_out_3)
) ∨
(
forall (flat : (List Int)) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (FlatPoints flat_out_2 pts_out_2)) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 (retval + 1) right)) (PreH3 : (retval < right)) (PreH4 : (retval <= left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out)) (PreH8 : (PointPermutation pts_l pts_out)) (PreH9 : (PointSameOutsideRange pts_l pts_out left right)) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat)) (PreH17 : (((@Zlength Int) (flat)) = (2 * n))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  TT && emp 
|--
  EX pts_out_3 : (List point),
  “ (FlatPoints flat_out_2 pts_out_3) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_3 left right) ”
  &&  emp
)

noncomputable def quicksort_points_range_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2)) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out)) (PreH8 : (PointPermutation pts_l pts_out)) (PreH9 : (PointSameOutsideRange pts_l pts_out left right)) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat)) (PreH17 : (((@Zlength Int) (flat)) = (2 * n))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
|--
  EX flat_out_3 : (List Int), EX pts_out_3 : (List point),
  “ (FlatPoints flat_out_3 pts_out_3) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_3 left right) ”
  &&  (intArray.full coords (2 * n) flat_out_3)
) ∨
(
forall (flat : (List Int)) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2)) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out)) (PreH8 : (PointPermutation pts_l pts_out)) (PreH9 : (PointSameOutsideRange pts_l pts_out left right)) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat)) (PreH17 : (((@Zlength Int) (flat)) = (2 * n))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  TT && emp 
|--
  EX pts_out_3 : (List point),
  “ (FlatPoints flat_out_2 pts_out_3) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out_3 left right) ”
  &&  emp
)

noncomputable def quicksort_points_range_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (PointFlatModel flat)) (PreH8 : (((@Zlength Int) (flat)) = (2 * n))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) ,
  (intArray.full coords (2 * n) flat)
|--
  EX flat_out : (List Int), EX pts_out : (List point),
  “ (FlatPoints flat_out pts_out) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out left right) ”
  &&  (intArray.full coords (2 * n) flat_out)
) ∨
(
forall (flat : (List Int)) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)) (PreH7 : (PointFlatModel flat)) (PreH8 : (((@Zlength Int) (flat)) = (2 * n))) (PreH9 : ((-10000) <= gx)) (PreH10 : (gx <= 10000)) (PreH11 : ((-10000) <= gy)) (PreH12 : (gy <= 10000)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) ,
  TT && emp 
|--
  EX pts_out : (List point),
  “ (FlatPoints flat pts_out) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out left right) ”
  &&  emp
)

noncomputable def quicksort_points_range_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left < right)) (PreH5 : (right < n)) (PreH6 : (PointFlatModel flat)) (PreH7 : (((@Zlength Int) (flat)) = (2 * n))) (PreH8 : ((-10000) <= gx)) (PreH9 : (gx <= 10000)) (PreH10 : ((-10000) <= gy)) (PreH11 : (gy <= 10000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH14 : (((@Zlength point) (pts_l)) = n)) (PreH15 : (FlatPoints flat pts_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat)
|--
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right < n) ” &&
  “ (PointFlatModel flat) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (intArray.full coords (2 * n) flat)

noncomputable def quicksort_points_range_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (FlatPoints flat_out pts_out)) (PreH5 : (PointPermutation pts_l pts_out)) (PreH6 : (PointSameOutsideRange pts_l pts_out left right)) (PreH7 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 50000)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < right)) (PreH12 : (right < n)) (PreH13 : (PointFlatModel flat)) (PreH14 : (((@Zlength Int) (flat)) = (2 * n))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH21 : (((@Zlength point) (pts_l)) = n)) (PreH22 : (FlatPoints flat pts_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out) ” &&
  “ (((@Zlength Int) (flat_out)) = (2 * n)) ” &&
  “ (PointFlatModel flat_out) ”
) ∨
(
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out)) (PreH17 : (PointPermutation pts_l pts_out)) (PreH18 : (PointSameOutsideRange pts_l pts_out left right)) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 50000)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat)) (PreH26 : (((@Zlength Int) (flat)) = (2 * n))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (PointFlatModel flat_out) ” &&
  “ (((@Zlength Int) (flat_out)) = (2 * n)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out) ”
)

noncomputable def quicksort_points_range_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out)) (PreH17 : (PointPermutation pts_l pts_out)) (PreH18 : (PointSameOutsideRange pts_l pts_out left right)) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 50000)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat)) (PreH26 : (((@Zlength Int) (flat)) = (2 * n))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (PointFlatModel flat_out) ”

noncomputable def quicksort_points_range_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out)) (PreH17 : (PointPermutation pts_l pts_out)) (PreH18 : (PointSameOutsideRange pts_l pts_out left right)) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 50000)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat)) (PreH26 : (((@Zlength Int) (flat)) = (2 * n))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (((@Zlength Int) (flat_out)) = (2 * n)) ”

noncomputable def quicksort_points_range_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out)) (PreH17 : (PointPermutation pts_l pts_out)) (PreH18 : (PointSameOutsideRange pts_l pts_out left right)) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 50000)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat)) (PreH26 : (((@Zlength Int) (flat)) = (2 * n))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out) ”

noncomputable def quicksort_points_range_partial_solve_wit_2_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval > left)) (PreH14 : (left <= retval)) (PreH15 : (retval <= right)) (PreH16 : (FlatPoints flat_out pts_out)) (PreH17 : (PointPermutation pts_l pts_out)) (PreH18 : (PointSameOutsideRange pts_l pts_out left right)) (PreH19 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 50000)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < right)) (PreH24 : (right < n)) (PreH25 : (PointFlatModel flat)) (PreH26 : (((@Zlength Int) (flat)) = (2 * n))) (PreH27 : ((-10000) <= gx)) (PreH28 : (gx <= 10000)) (PreH29 : ((-10000) <= gy)) (PreH30 : (gy <= 10000)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH33 : (((@Zlength point) (pts_l)) = n)) (PreH34 : (FlatPoints flat pts_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out) ”

noncomputable def quicksort_points_range_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (FlatPoints flat_out pts_out)) (PreH5 : (PointPermutation pts_l pts_out)) (PreH6 : (PointSameOutsideRange pts_l pts_out left right)) (PreH7 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 50000)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < right)) (PreH12 : (right < n)) (PreH13 : (PointFlatModel flat)) (PreH14 : (((@Zlength Int) (flat)) = (2 * n))) (PreH15 : ((-10000) <= gx)) (PreH16 : (gx <= 10000)) (PreH17 : ((-10000) <= gy)) (PreH18 : (gy <= 10000)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH21 : (((@Zlength point) (pts_l)) = n)) (PreH22 : (FlatPoints flat pts_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= (retval - 1)) ” &&
  “ ((retval - 1) < n) ” &&
  “ (PointFlatModel flat_out) ” &&
  “ (((@Zlength Int) (flat_out)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out) ” &&
  “ (retval > left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (FlatPoints flat_out pts_out) ” &&
  “ (PointPermutation pts_l pts_out) ” &&
  “ (PointSameOutsideRange pts_l pts_out left right) ” &&
  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right < n) ” &&
  “ (PointFlatModel flat) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (intArray.full coords (2 * n) flat_out)

noncomputable def quicksort_points_range_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  quicksort_points_range_partial_solve_wit_2_pure (programVariables := programVariables) -> quicksort_points_range_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def quicksort_points_range_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (retval < right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2)) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out)) (PreH8 : (PointPermutation pts_l pts_out)) (PreH9 : (PointSameOutsideRange pts_l pts_out left right)) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat)) (PreH17 : (((@Zlength Int) (flat)) = (2 * n))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out_2) ” &&
  “ (((@Zlength Int) (flat_out_2)) = (2 * n)) ” &&
  “ (PointFlatModel flat_out_2) ”
) ∨
(
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2)) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out)) (PreH20 : (PointPermutation pts_l pts_out)) (PreH21 : (PointSameOutsideRange pts_l pts_out left right)) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH23 : ((0 : Int) <= n)) (PreH24 : (n <= 50000)) (PreH25 : ((0 : Int) <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat)) (PreH29 : (((@Zlength Int) (flat)) = (2 * n))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (PointFlatModel flat_out_2) ” &&
  “ (((@Zlength Int) (flat_out_2)) = (2 * n)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out_2) ”
)

noncomputable def quicksort_points_range_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2)) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out)) (PreH20 : (PointPermutation pts_l pts_out)) (PreH21 : (PointSameOutsideRange pts_l pts_out left right)) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH23 : ((0 : Int) <= n)) (PreH24 : (n <= 50000)) (PreH25 : ((0 : Int) <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat)) (PreH29 : (((@Zlength Int) (flat)) = (2 * n))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (PointFlatModel flat_out_2) ”

noncomputable def quicksort_points_range_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2)) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out)) (PreH20 : (PointPermutation pts_l pts_out)) (PreH21 : (PointSameOutsideRange pts_l pts_out left right)) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH23 : ((0 : Int) <= n)) (PreH24 : (n <= 50000)) (PreH25 : ((0 : Int) <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat)) (PreH29 : (((@Zlength Int) (flat)) = (2 * n))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (((@Zlength Int) (flat_out_2)) = (2 * n)) ”

noncomputable def quicksort_points_range_partial_solve_wit_3_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2)) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out)) (PreH20 : (PointPermutation pts_l pts_out)) (PreH21 : (PointSameOutsideRange pts_l pts_out left right)) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH23 : ((0 : Int) <= n)) (PreH24 : (n <= 50000)) (PreH25 : ((0 : Int) <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat)) (PreH29 : (((@Zlength Int) (flat)) = (2 * n))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out_2) ”

noncomputable def quicksort_points_range_partial_solve_wit_3_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (FlatPoints flat_out_2 pts_out_2)) (PreH15 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH16 : (retval > left)) (PreH17 : (left <= retval)) (PreH18 : (retval <= right)) (PreH19 : (FlatPoints flat_out pts_out)) (PreH20 : (PointPermutation pts_l pts_out)) (PreH21 : (PointSameOutsideRange pts_l pts_out left right)) (PreH22 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH23 : ((0 : Int) <= n)) (PreH24 : (n <= 50000)) (PreH25 : ((0 : Int) <= left)) (PreH26 : (left < right)) (PreH27 : (right < n)) (PreH28 : (PointFlatModel flat)) (PreH29 : (((@Zlength Int) (flat)) = (2 * n))) (PreH30 : ((-10000) <= gx)) (PreH31 : (gx <= 10000)) (PreH32 : ((-10000) <= gy)) (PreH33 : (gy <= 10000)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH36 : (((@Zlength point) (pts_l)) = n)) (PreH37 : (FlatPoints flat pts_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out_2) ”

noncomputable def quicksort_points_range_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) (flat_out_2 : (List Int)) (pts_out_2 : (List point)) ,
forall (PreH1 : (retval < right)) (PreH2 : (FlatPoints flat_out_2 pts_out_2)) (PreH3 : (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1))) (PreH4 : (retval > left)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (FlatPoints flat_out pts_out)) (PreH8 : (PointPermutation pts_l pts_out)) (PreH9 : (PointSameOutsideRange pts_l pts_out left right)) (PreH10 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left < right)) (PreH15 : (right < n)) (PreH16 : (PointFlatModel flat)) (PreH17 : (((@Zlength Int) (flat)) = (2 * n))) (PreH18 : ((-10000) <= gx)) (PreH19 : (gx <= 10000)) (PreH20 : ((-10000) <= gy)) (PreH21 : (gy <= 10000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH24 : (((@Zlength point) (pts_l)) = n)) (PreH25 : (FlatPoints flat pts_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out_2)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (PointFlatModel flat_out_2) ” &&
  “ (((@Zlength Int) (flat_out_2)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out_2) ” &&
  “ (retval < right) ” &&
  “ (FlatPoints flat_out_2 pts_out_2) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat_out pts_out_2 left (retval - 1)) ” &&
  “ (retval > left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (FlatPoints flat_out pts_out) ” &&
  “ (PointPermutation pts_l pts_out) ” &&
  “ (PointSameOutsideRange pts_l pts_out left right) ” &&
  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right < n) ” &&
  “ (PointFlatModel flat) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (intArray.full coords (2 * n) flat_out_2)

noncomputable def quicksort_points_range_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  quicksort_points_range_partial_solve_wit_3_pure (programVariables := programVariables) -> quicksort_points_range_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def quicksort_points_range_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out)) (PreH6 : (PointPermutation pts_l pts_out)) (PreH7 : (PointSameOutsideRange pts_l pts_out left right)) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat)) (PreH15 : (((@Zlength Int) (flat)) = (2 * n))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out) ” &&
  “ (((@Zlength Int) (flat_out)) = (2 * n)) ” &&
  “ (PointFlatModel flat_out) ”
) ∨
(
forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out)) (PreH18 : (PointPermutation pts_l pts_out)) (PreH19 : (PointSameOutsideRange pts_l pts_out left right)) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH21 : ((0 : Int) <= n)) (PreH22 : (n <= 50000)) (PreH23 : ((0 : Int) <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat)) (PreH27 : (((@Zlength Int) (flat)) = (2 * n))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (PointFlatModel flat_out) ” &&
  “ (((@Zlength Int) (flat_out)) = (2 * n)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out) ”
)

noncomputable def quicksort_points_range_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out)) (PreH18 : (PointPermutation pts_l pts_out)) (PreH19 : (PointSameOutsideRange pts_l pts_out left right)) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH21 : ((0 : Int) <= n)) (PreH22 : (n <= 50000)) (PreH23 : ((0 : Int) <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat)) (PreH27 : (((@Zlength Int) (flat)) = (2 * n))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (PointFlatModel flat_out) ”

noncomputable def quicksort_points_range_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out)) (PreH18 : (PointPermutation pts_l pts_out)) (PreH19 : (PointSameOutsideRange pts_l pts_out left right)) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH21 : ((0 : Int) <= n)) (PreH22 : (n <= 50000)) (PreH23 : ((0 : Int) <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat)) (PreH27 : (((@Zlength Int) (flat)) = (2 * n))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ (((@Zlength Int) (flat_out)) = (2 * n)) ”

noncomputable def quicksort_points_range_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out)) (PreH18 : (PointPermutation pts_l pts_out)) (PreH19 : (PointSameOutsideRange pts_l pts_out left right)) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH21 : ((0 : Int) <= n)) (PreH22 : (n <= 50000)) (PreH23 : ((0 : Int) <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat)) (PreH27 : (((@Zlength Int) (flat)) = (2 * n))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out) ”

noncomputable def quicksort_points_range_partial_solve_wit_4_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (gy >= INT_MIN)) (PreH8 : (gx >= INT_MIN)) (PreH9 : (right >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval < right)) (PreH14 : (retval <= left)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (FlatPoints flat_out pts_out)) (PreH18 : (PointPermutation pts_l pts_out)) (PreH19 : (PointSameOutsideRange pts_l pts_out left right)) (PreH20 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH21 : ((0 : Int) <= n)) (PreH22 : (n <= 50000)) (PreH23 : ((0 : Int) <= left)) (PreH24 : (left < right)) (PreH25 : (right < n)) (PreH26 : (PointFlatModel flat)) (PreH27 : (((@Zlength Int) (flat)) = (2 * n))) (PreH28 : ((-10000) <= gx)) (PreH29 : (gx <= 10000)) (PreH30 : ((-10000) <= gy)) (PreH31 : (gy <= 10000)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH34 : (((@Zlength point) (pts_l)) = n)) (PreH35 : (FlatPoints flat pts_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "coords" ) )) # Ptr |-> (coords))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "gx" ) )) # Int |-> (gx))
  ** ((( &( "gy" ) )) # Int |-> (gy))
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out) ”

noncomputable def quicksort_points_range_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (coords : Int) (n : Int) (left : Int) (right : Int) (gx : Int) (gy : Int) (pts_l : (List point)) (retval : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (FlatPoints flat_out pts_out)) (PreH6 : (PointPermutation pts_l pts_out)) (PreH7 : (PointSameOutsideRange pts_l pts_out left right)) (PreH8 : (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right < n)) (PreH14 : (PointFlatModel flat)) (PreH15 : (((@Zlength Int) (flat)) = (2 * n))) (PreH16 : ((-10000) <= gx)) (PreH17 : (gx <= 10000)) (PreH18 : ((-10000) <= gy)) (PreH19 : (gy <= 10000)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat)) (PreH22 : (((@Zlength point) (pts_l)) = n)) (PreH23 : (FlatPoints flat pts_l)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full coords (2 * n) flat_out)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (PointFlatModel flat_out) ” &&
  “ (((@Zlength Int) (flat_out)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat_out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat_out) ” &&
  “ (retval < right) ” &&
  “ (retval <= left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (FlatPoints flat_out pts_out) ” &&
  “ (PointPermutation pts_l pts_out) ” &&
  “ (PointSameOutsideRange pts_l pts_out left right) ” &&
  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out left right retval) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right < n) ” &&
  “ (PointFlatModel flat) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (intArray.full coords (2 * n) flat_out)

noncomputable def quicksort_points_range_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  quicksort_points_range_partial_solve_wit_4_pure (programVariables := programVariables) -> quicksort_points_range_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def sort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def sort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (FlatPoints flat_out pts_out)) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out (0 : Int) (n - 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength point) (pts_l)) = n)) (PreH6 : (FlatPoints flat pts_l)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  (intArray.full pts (2 * n) flat_out)
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
|--
  EX flat_out_2 : (List Int), EX pts_out_2 : (List point),
  “ (FlatPoints flat_out_2 pts_out_2) ” &&
  “ (PointPermutation pts_l pts_out_2) ” &&
  “ (PolarSorted (mk_point (gx) (gy)) pts_out_2) ”
  &&  ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat_out_2)
) ∨
(
forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (n : Int) (flat_out : (List Int)) (pts_out : (List point)) ,
forall (PreH1 : (FlatPoints flat_out pts_out)) (PreH2 : (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out (0 : Int) (n - 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength point) (pts_l)) = n)) (PreH6 : (FlatPoints flat pts_l)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  TT && emp 
|--
  EX pts_out_2 : (List point),
  “ (FlatPoints flat_out pts_out_2) ” &&
  “ (PointPermutation pts_l pts_out_2) ” &&
  “ (PolarSorted (mk_point (gx) (gy)) pts_out_2) ”
  &&  emp
)

noncomputable def sort_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ (gy <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gx) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ (PointFlatModel flat) ”
) ∨
(
forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ (PointFlatModel flat) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ”
)

noncomputable def sort_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ (PointFlatModel flat) ”

noncomputable def sort_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ (((@Zlength Int) (flat)) = (2 * n)) ”

noncomputable def sort_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ ((-10000) <= gx) ”

noncomputable def sort_partial_solve_wit_1_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ (gx <= 10000) ”

noncomputable def sort_partial_solve_wit_1_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ ((-10000) <= gy) ”

noncomputable def sort_partial_solve_wit_1_pure_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ (gy <= 10000) ”

noncomputable def sort_partial_solve_wit_1_pure_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ”

noncomputable def sort_partial_solve_wit_1_pure_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : (gy <= INT_MAX)) (PreH2 : (gx <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (gy >= INT_MIN)) (PreH5 : (gx >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : (((@Zlength point) (pts_l)) = n)) (PreH10 : (FlatPoints flat pts_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((( &( "coords" ) )) # Ptr |-> (pts))
  ** ((( &( "pts" ) )) # Ptr |-> (pts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ”

noncomputable def sort_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (flat : (List Int)) (pts_l : (List point)) (gx : Int) (gy : Int) (pts : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength point) (pts_l)) = n)) (PreH4 : (FlatPoints flat pts_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l))))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l))))) ,
  ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (PointFlatModel flat) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (intArray.full pts (2 * n) flat)
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))

noncomputable def sort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  sort_partial_solve_wit_1_pure (programVariables := programVariables) -> sort_partial_solve_wit_1_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_cmp_polar_values_safety_wit_1 : cmp_polar_values_safety_wit_1 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_2 : cmp_polar_values_safety_wit_2 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_3 : cmp_polar_values_safety_wit_3 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_4 : cmp_polar_values_safety_wit_4 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_5 : cmp_polar_values_safety_wit_5 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_6 : cmp_polar_values_safety_wit_6 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_7 : cmp_polar_values_safety_wit_7 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_8 : cmp_polar_values_safety_wit_8 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_9 : cmp_polar_values_safety_wit_9 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_10 : cmp_polar_values_safety_wit_10 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_11 : cmp_polar_values_safety_wit_11 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_12 : cmp_polar_values_safety_wit_12 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_13 : cmp_polar_values_safety_wit_13 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_14 : cmp_polar_values_safety_wit_14 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_15 : cmp_polar_values_safety_wit_15 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_16 : cmp_polar_values_safety_wit_16 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_17 : cmp_polar_values_safety_wit_17 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_18 : cmp_polar_values_safety_wit_18 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_19 : cmp_polar_values_safety_wit_19 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_20 : cmp_polar_values_safety_wit_20 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_21 : cmp_polar_values_safety_wit_21 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_22 : cmp_polar_values_safety_wit_22 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_23 : cmp_polar_values_safety_wit_23 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_24 : cmp_polar_values_safety_wit_24 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_25 : cmp_polar_values_safety_wit_25 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_26 : cmp_polar_values_safety_wit_26 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_27 : cmp_polar_values_safety_wit_27 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_28 : cmp_polar_values_safety_wit_28 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_29 : cmp_polar_values_safety_wit_29 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_30 : cmp_polar_values_safety_wit_30 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_31 : cmp_polar_values_safety_wit_31 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_32 : cmp_polar_values_safety_wit_32 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_33 : cmp_polar_values_safety_wit_33 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_34 : cmp_polar_values_safety_wit_34 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_35 : cmp_polar_values_safety_wit_35 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_36 : cmp_polar_values_safety_wit_36 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_37 : cmp_polar_values_safety_wit_37 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_38 : cmp_polar_values_safety_wit_38 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_39 : cmp_polar_values_safety_wit_39 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_40 : cmp_polar_values_safety_wit_40 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_41 : cmp_polar_values_safety_wit_41 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_42 : cmp_polar_values_safety_wit_42 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_43 : cmp_polar_values_safety_wit_43 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_44 : cmp_polar_values_safety_wit_44 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_45 : cmp_polar_values_safety_wit_45 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_46 : cmp_polar_values_safety_wit_46 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_47 : cmp_polar_values_safety_wit_47 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_48 : cmp_polar_values_safety_wit_48 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_49 : cmp_polar_values_safety_wit_49 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_50 : cmp_polar_values_safety_wit_50 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_51 : cmp_polar_values_safety_wit_51 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_52 : cmp_polar_values_safety_wit_52 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_53 : cmp_polar_values_safety_wit_53 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_54 : cmp_polar_values_safety_wit_54 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_55 : cmp_polar_values_safety_wit_55 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_56 : cmp_polar_values_safety_wit_56 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_57 : cmp_polar_values_safety_wit_57 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_58 : cmp_polar_values_safety_wit_58 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_59 : cmp_polar_values_safety_wit_59 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_60 : cmp_polar_values_safety_wit_60 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_61 : cmp_polar_values_safety_wit_61 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_62 : cmp_polar_values_safety_wit_62 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_63 : cmp_polar_values_safety_wit_63 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_64 : cmp_polar_values_safety_wit_64 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_65 : cmp_polar_values_safety_wit_65 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_66 : cmp_polar_values_safety_wit_66 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_67 : cmp_polar_values_safety_wit_67 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_68 : cmp_polar_values_safety_wit_68 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_69 : cmp_polar_values_safety_wit_69 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_70 : cmp_polar_values_safety_wit_70 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_71 : cmp_polar_values_safety_wit_71 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_72 : cmp_polar_values_safety_wit_72 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_73 : cmp_polar_values_safety_wit_73 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_74 : cmp_polar_values_safety_wit_74 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_75 : cmp_polar_values_safety_wit_75 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_76 : cmp_polar_values_safety_wit_76 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_77 : cmp_polar_values_safety_wit_77 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_78 : cmp_polar_values_safety_wit_78 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_79 : cmp_polar_values_safety_wit_79 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_80 : cmp_polar_values_safety_wit_80 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_81 : cmp_polar_values_safety_wit_81 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_82 : cmp_polar_values_safety_wit_82 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_83 : cmp_polar_values_safety_wit_83 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_84 : cmp_polar_values_safety_wit_84 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_85 : cmp_polar_values_safety_wit_85 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_86 : cmp_polar_values_safety_wit_86 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_87 : cmp_polar_values_safety_wit_87 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_88 : cmp_polar_values_safety_wit_88 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_89 : cmp_polar_values_safety_wit_89 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_90 : cmp_polar_values_safety_wit_90 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_91 : cmp_polar_values_safety_wit_91 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_92 : cmp_polar_values_safety_wit_92 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_93 : cmp_polar_values_safety_wit_93 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_94 : cmp_polar_values_safety_wit_94 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_95 : cmp_polar_values_safety_wit_95 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_96 : cmp_polar_values_safety_wit_96 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_97 : cmp_polar_values_safety_wit_97 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_98 : cmp_polar_values_safety_wit_98 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_99 : cmp_polar_values_safety_wit_99 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_100 : cmp_polar_values_safety_wit_100 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_101 : cmp_polar_values_safety_wit_101 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_102 : cmp_polar_values_safety_wit_102 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_103 : cmp_polar_values_safety_wit_103 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_104 : cmp_polar_values_safety_wit_104 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_105 : cmp_polar_values_safety_wit_105 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_106 : cmp_polar_values_safety_wit_106 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_107 : cmp_polar_values_safety_wit_107 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_108 : cmp_polar_values_safety_wit_108 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_109 : cmp_polar_values_safety_wit_109 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_110 : cmp_polar_values_safety_wit_110 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_111 : cmp_polar_values_safety_wit_111 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_112 : cmp_polar_values_safety_wit_112 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_113 : cmp_polar_values_safety_wit_113 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_114 : cmp_polar_values_safety_wit_114 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_115 : cmp_polar_values_safety_wit_115 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_116 : cmp_polar_values_safety_wit_116 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_117 : cmp_polar_values_safety_wit_117 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_118 : cmp_polar_values_safety_wit_118 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_119 : cmp_polar_values_safety_wit_119 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_120 : cmp_polar_values_safety_wit_120 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_121 : cmp_polar_values_safety_wit_121 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_122 : cmp_polar_values_safety_wit_122 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_123 : cmp_polar_values_safety_wit_123 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_124 : cmp_polar_values_safety_wit_124 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_125 : cmp_polar_values_safety_wit_125 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_126 : cmp_polar_values_safety_wit_126 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_127 : cmp_polar_values_safety_wit_127 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_128 : cmp_polar_values_safety_wit_128 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_129 : cmp_polar_values_safety_wit_129 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_130 : cmp_polar_values_safety_wit_130 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_131 : cmp_polar_values_safety_wit_131 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_132 : cmp_polar_values_safety_wit_132 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_133 : cmp_polar_values_safety_wit_133 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_134 : cmp_polar_values_safety_wit_134 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_135 : cmp_polar_values_safety_wit_135 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_136 : cmp_polar_values_safety_wit_136 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_137 : cmp_polar_values_safety_wit_137 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_138 : cmp_polar_values_safety_wit_138 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_139 : cmp_polar_values_safety_wit_139 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_140 : cmp_polar_values_safety_wit_140 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_141 : cmp_polar_values_safety_wit_141 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_142 : cmp_polar_values_safety_wit_142 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_143 : cmp_polar_values_safety_wit_143 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_144 : cmp_polar_values_safety_wit_144 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_145 : cmp_polar_values_safety_wit_145 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_146 : cmp_polar_values_safety_wit_146 (programVariables := programVariables)
  proof_of_cmp_polar_values_safety_wit_147 : cmp_polar_values_safety_wit_147 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_1 : swap_points_safety_wit_1 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_2 : swap_points_safety_wit_2 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_3 : swap_points_safety_wit_3 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_4 : swap_points_safety_wit_4 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_5 : swap_points_safety_wit_5 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_6 : swap_points_safety_wit_6 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_7 : swap_points_safety_wit_7 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_8 : swap_points_safety_wit_8 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_9 : swap_points_safety_wit_9 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_10 : swap_points_safety_wit_10 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_11 : swap_points_safety_wit_11 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_12 : swap_points_safety_wit_12 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_13 : swap_points_safety_wit_13 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_14 : swap_points_safety_wit_14 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_15 : swap_points_safety_wit_15 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_16 : swap_points_safety_wit_16 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_17 : swap_points_safety_wit_17 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_18 : swap_points_safety_wit_18 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_19 : swap_points_safety_wit_19 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_20 : swap_points_safety_wit_20 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_21 : swap_points_safety_wit_21 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_22 : swap_points_safety_wit_22 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_23 : swap_points_safety_wit_23 (programVariables := programVariables)
  proof_of_swap_points_safety_wit_24 : swap_points_safety_wit_24 (programVariables := programVariables)
  proof_of_swap_points_partial_solve_wit_1 : swap_points_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_swap_points_partial_solve_wit_2 : swap_points_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_swap_points_partial_solve_wit_3 : swap_points_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_swap_points_partial_solve_wit_4 : swap_points_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_swap_points_partial_solve_wit_5 : swap_points_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_swap_points_partial_solve_wit_6 : swap_points_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_swap_points_partial_solve_wit_7 : swap_points_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_swap_points_partial_solve_wit_8 : swap_points_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_1 : partition_points_safety_wit_1 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_2 : partition_points_safety_wit_2 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_3 : partition_points_safety_wit_3 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_4 : partition_points_safety_wit_4 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_5 : partition_points_safety_wit_5 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_6 : partition_points_safety_wit_6 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_7 : partition_points_safety_wit_7 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_8 : partition_points_safety_wit_8 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_9 : partition_points_safety_wit_9 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_10 : partition_points_safety_wit_10 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_11 : partition_points_safety_wit_11 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_12 : partition_points_safety_wit_12 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_13 : partition_points_safety_wit_13 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_14 : partition_points_safety_wit_14 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_15 : partition_points_safety_wit_15 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_16 : partition_points_safety_wit_16 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_17 : partition_points_safety_wit_17 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_18 : partition_points_safety_wit_18 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_19 : partition_points_safety_wit_19 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_20 : partition_points_safety_wit_20 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_21 : partition_points_safety_wit_21 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_22 : partition_points_safety_wit_22 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_23 : partition_points_safety_wit_23 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_24 : partition_points_safety_wit_24 (programVariables := programVariables)
  proof_of_partition_points_safety_wit_25 : partition_points_safety_wit_25 (programVariables := programVariables)
  proof_of_partition_points_partial_solve_wit_1 : partition_points_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_partition_points_partial_solve_wit_2 : partition_points_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_partition_points_partial_solve_wit_3 : partition_points_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_partition_points_partial_solve_wit_4 : partition_points_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_partition_points_partial_solve_wit_5 : partition_points_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_partition_points_partial_solve_wit_6 : partition_points_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_partition_points_partial_solve_wit_7 : partition_points_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_quicksort_points_range_safety_wit_1 : quicksort_points_range_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_points_range_safety_wit_2 : quicksort_points_range_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_points_range_safety_wit_3 : quicksort_points_range_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_points_range_safety_wit_4 : quicksort_points_range_safety_wit_4 (programVariables := programVariables)
  proof_of_quicksort_points_range_safety_wit_5 : quicksort_points_range_safety_wit_5 (programVariables := programVariables)
  proof_of_quicksort_points_range_safety_wit_6 : quicksort_points_range_safety_wit_6 (programVariables := programVariables)
  proof_of_quicksort_points_range_safety_wit_7 : quicksort_points_range_safety_wit_7 (programVariables := programVariables)
  proof_of_quicksort_points_range_partial_solve_wit_1 : quicksort_points_range_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_quicksort_points_range_partial_solve_wit_2 : quicksort_points_range_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_quicksort_points_range_partial_solve_wit_3 : quicksort_points_range_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_quicksort_points_range_partial_solve_wit_4 : quicksort_points_range_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sort_safety_wit_1 : sort_safety_wit_1 (programVariables := programVariables)
  proof_of_sort_safety_wit_2 : sort_safety_wit_2 (programVariables := programVariables)
  proof_of_sort_safety_wit_3 : sort_safety_wit_3 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_1 : sort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_1 : cmp_polar_values_return_wit_1 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_2 : cmp_polar_values_return_wit_2 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_3 : cmp_polar_values_return_wit_3 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_4 : cmp_polar_values_return_wit_4 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_5 : cmp_polar_values_return_wit_5 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_6 : cmp_polar_values_return_wit_6 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_7 : cmp_polar_values_return_wit_7 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_8 : cmp_polar_values_return_wit_8 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_9 : cmp_polar_values_return_wit_9 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_10 : cmp_polar_values_return_wit_10 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_11 : cmp_polar_values_return_wit_11 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_12 : cmp_polar_values_return_wit_12 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_13 : cmp_polar_values_return_wit_13 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_14 : cmp_polar_values_return_wit_14 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_15 : cmp_polar_values_return_wit_15 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_16 : cmp_polar_values_return_wit_16 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_17 : cmp_polar_values_return_wit_17 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_18 : cmp_polar_values_return_wit_18 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_19 : cmp_polar_values_return_wit_19 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_20 : cmp_polar_values_return_wit_20 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_21 : cmp_polar_values_return_wit_21 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_22 : cmp_polar_values_return_wit_22 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_23 : cmp_polar_values_return_wit_23 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_24 : cmp_polar_values_return_wit_24 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_25 : cmp_polar_values_return_wit_25 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_26 : cmp_polar_values_return_wit_26 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_27 : cmp_polar_values_return_wit_27 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_28 : cmp_polar_values_return_wit_28 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_29 : cmp_polar_values_return_wit_29 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_30 : cmp_polar_values_return_wit_30 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_31 : cmp_polar_values_return_wit_31 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_32 : cmp_polar_values_return_wit_32 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_33 : cmp_polar_values_return_wit_33 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_34 : cmp_polar_values_return_wit_34 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_35 : cmp_polar_values_return_wit_35 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_36 : cmp_polar_values_return_wit_36 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_37 : cmp_polar_values_return_wit_37 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_38 : cmp_polar_values_return_wit_38 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_39 : cmp_polar_values_return_wit_39 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_40 : cmp_polar_values_return_wit_40 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_41 : cmp_polar_values_return_wit_41 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_42 : cmp_polar_values_return_wit_42 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_43 : cmp_polar_values_return_wit_43 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_44 : cmp_polar_values_return_wit_44 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_45 : cmp_polar_values_return_wit_45 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_46 : cmp_polar_values_return_wit_46 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_47 : cmp_polar_values_return_wit_47 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_48 : cmp_polar_values_return_wit_48 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_49 : cmp_polar_values_return_wit_49 (programVariables := programVariables)
  proof_of_cmp_polar_values_return_wit_50 : cmp_polar_values_return_wit_50 (programVariables := programVariables)
  proof_of_swap_points_return_wit_1 : swap_points_return_wit_1 (programVariables := programVariables)
  proof_of_partition_points_entail_wit_1 : partition_points_entail_wit_1 (programVariables := programVariables)
  proof_of_partition_points_entail_wit_2_1 : partition_points_entail_wit_2_1 (programVariables := programVariables)
  proof_of_partition_points_entail_wit_2_2 : partition_points_entail_wit_2_2 (programVariables := programVariables)
  proof_of_partition_points_return_wit_1 : partition_points_return_wit_1 (programVariables := programVariables)
  proof_of_partition_points_partial_solve_wit_5_pure : partition_points_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_quicksort_points_range_entail_wit_1 : quicksort_points_range_entail_wit_1 (programVariables := programVariables)
  proof_of_quicksort_points_range_return_wit_1 : quicksort_points_range_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_points_range_return_wit_2 : quicksort_points_range_return_wit_2 (programVariables := programVariables)
  proof_of_quicksort_points_range_return_wit_3 : quicksort_points_range_return_wit_3 (programVariables := programVariables)
  proof_of_quicksort_points_range_return_wit_4 : quicksort_points_range_return_wit_4 (programVariables := programVariables)
  proof_of_quicksort_points_range_partial_solve_wit_2_pure : quicksort_points_range_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_quicksort_points_range_partial_solve_wit_3_pure : quicksort_points_range_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_quicksort_points_range_partial_solve_wit_4_pure : quicksort_points_range_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_sort_return_wit_1 : sort_return_wit_1 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_1_pure : sort_partial_solve_wit_1_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_goal
