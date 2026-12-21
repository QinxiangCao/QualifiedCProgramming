import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program
import SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance annoying_math_homework_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def digits_sum_init_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_full power 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_full power 20)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((power + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg power 1 20)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** (intArray.undef_full dp 200)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= 20)) (PreH3 : (((@Zlength Int) (power_l)) = i)) (PreH4 : (PowerPrefix power_l i)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.seg power (0 : Int) i power_l)
  ** (intArray.undef_seg power i 20)
|--
  “ (20 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 20) ”

noncomputable def digits_sum_init_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  ((( &( "bef" ) )) # Int64 |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.seg power (0 : Int) i power_l)
  ** (intArray.undef_seg power i 20)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def digits_sum_init_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  ((( &( "bef" ) )) # Int64 |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.seg power (0 : Int) i power_l)
  ** (intArray.undef_seg power i 20)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) i power_l)
  ** ((( &( "bef" ) )) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)
|--
  “ ((((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) i power_l)
  ** ((( &( "bef" ) )) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)
|--
  “ (((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10)) ”
) ∨
(
forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) i power_l)
  ** ((( &( "bef" ) )) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)
|--
  “ (((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10)) ”
)

noncomputable def digits_sum_init_safety_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) i power_l)
  ** ((( &( "bef" ) )) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)
|--
  “ (((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) <= 9223372036854775807) ”

noncomputable def digits_sum_init_safety_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) i power_l)
  ** ((( &( "bef" ) )) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)
|--
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10)) ”

noncomputable def digits_sum_init_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) i power_l)
  ** ((( &( "bef" ) )) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) i power_l)
  ** ((( &( "bef" ) )) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def digits_sum_init_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) (i + 1) (power_l ++ ((signed_last_nbits ((Z.rem ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) 1000000007)) (32)) :: (@List.nil Int))))
  ** (intArray.undef_seg power (i + 1) 20)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def digits_sum_init_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) (i + 1) (power_l ++ ((signed_last_nbits ((Z.rem ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) 1000000007)) (32)) :: (@List.nil Int))))
  ** (intArray.undef_seg power (i + 1) 20)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_full dp 200)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** (intArray.undef_full dp 200)
  ** (intArray.seg power (0 : Int) i power_l)
  ** (intArray.undef_seg power i 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i <= 20)) (PreH3 : (((@Zlength Int) (dp_l)) = (i * 10))) (PreH4 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH5 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg dp (0 : Int) (i * 10) dp_l)
  ** (intArray.undef_seg dp (i * 10) 200)
  ** (intArray.full power 20 power_l)
|--
  “ (20 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 20) ”

noncomputable def digits_sum_init_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = (i * 10))) (PreH5 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH6 : (PowerTable power_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg dp (0 : Int) (i * 10) dp_l)
  ** (intArray.undef_seg dp (i * 10) 200)
  ** (intArray.full power 20 power_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < 20)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= 10)) (PreH5 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH6 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH7 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  “ (((i * 10) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * 10) + j)) ”

noncomputable def digits_sum_init_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  “ ((i * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * 10)) ”

noncomputable def digits_sum_init_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) (((i * 10) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg dp (((i * 10) + j) + 1) 200)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full power 20 power_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def digits_sum_init_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) (((i * 10) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg dp (((i * 10) + j) + 1) 200)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full power 20 power_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def digits_sum_init_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = (i * 10))) (PreH5 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH6 : (PowerTable power_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** (intArray.seg dp (0 : Int) (i * 10) dp_l)
  ** (intArray.undef_seg dp (i * 10) 200)
  ** (intArray.full power 20 power_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j <= 10)) (PreH3 : (((@Zlength Int) (dp_l)) = 200)) (PreH4 : (DigitDPBaseProgress dp_l j)) (PreH5 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ ((10 + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (10 + j)) ”

noncomputable def digits_sum_init_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  (intArray.full dp 200 ((@replace_Znth Int) ((10 + j)) (j) (dp_l)))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full power 20 power_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def digits_sum_init_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  (intArray.full dp 200 ((@replace_Znth Int) ((10 + j)) (j) (dp_l)))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full power 20 power_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def digits_sum_init_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (2 <= i)) (PreH2 : (i <= 20)) (PreH3 : (((@Zlength Int) (dp_l)) = 200)) (PreH4 : (DigitDPOuterProgress dp_l i)) (PreH5 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (20 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 20) ”

noncomputable def digits_sum_init_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i)) (PreH6 : (PowerTable power_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (2 <= i)) (PreH2 : (i < 20)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= 10)) (PreH5 : (((@Zlength Int) (dp_l)) = 200)) (PreH6 : (DigitDPRowProgress dp_l i j)) (PreH7 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (2 <= i)) (PreH2 : (i < 20)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 10)) (PreH7 : (((@Zlength Int) (dp_l)) = 200)) (PreH8 : (DigitDPCellProgress dp_l i j k)) (PreH9 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "sub_power" ) )) # Int64 |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ ((i - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 2)) ”

noncomputable def digits_sum_init_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "sub_power" ) )) # Int64 |->_)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def digits_sum_init_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007))) ”
) ∨
(
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007))) ”
)

noncomputable def digits_sum_init_safety_wit_40_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) <= 9223372036854775807) ”

noncomputable def digits_sum_init_safety_wit_40_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((-9223372036854775808) <= ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007))) ”

noncomputable def digits_sum_init_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((((Znth (i - 2) power_l (0 : Int)) * j) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth (i - 2) power_l (0 : Int)) * j) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - 2) power_l (0 : Int)) * j)) ”
) ∨
(
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth (i - 2) power_l (0 : Int)) * j) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - 2) power_l (0 : Int)) * j)) ”
)

noncomputable def digits_sum_init_safety_wit_42_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth (i - 2) power_l (0 : Int)) * j) <= 9223372036854775807) ”

noncomputable def digits_sum_init_safety_wit_42_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((-9223372036854775808) <= ((Znth (i - 2) power_l (0 : Int)) * j)) ”

noncomputable def digits_sum_init_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((((i - 1) * 10) + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * 10) + k)) ”

noncomputable def digits_sum_init_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((i - 1) * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * 10)) ”

noncomputable def digits_sum_init_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def digits_sum_init_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full dp 200 dp_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full dp 200 dp_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def digits_sum_init_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |->_)
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def digits_sum_init_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def digits_sum_init_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007))) ”
) ∨
(
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007))) ”
)

noncomputable def digits_sum_init_safety_wit_51_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) <= 9223372036854775807) ”

noncomputable def digits_sum_init_safety_wit_51_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((-9223372036854775808) <= ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007))) ”

noncomputable def digits_sum_init_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "new_dp" ) )) # Int64 |->_)
  ** (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((i * 10) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * 10) + j)) ”

noncomputable def digits_sum_init_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "new_dp" ) )) # Int64 |->_)
  ** (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((i * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * 10)) ”

noncomputable def digits_sum_init_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "new_dp" ) )) # Int64 |->_)
  ** (intArray.full dp 200 dp_l)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def digits_sum_init_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |-> ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)))
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (((i * 10) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * 10) + j)) ”

noncomputable def digits_sum_init_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |-> ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)))
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((i * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * 10)) ”

noncomputable def digits_sum_init_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** ((( &( "new_dp" ) )) # Int64 |-> ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)))
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "sub_power" ) )) # Int64 |-> ((Znth (i - 2) power_l (0 : Int))))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def digits_sum_init_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 ((@replace_Znth Int) (((i * 10) + j)) ((signed_last_nbits ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)) (32))) (dp_l)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def digits_sum_init_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 ((@replace_Znth Int) (((i * 10) + j)) ((signed_last_nbits ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)) (32))) (dp_l)))
  ** (intArray.full power 20 power_l)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def digits_sum_init_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def digits_sum_init_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "power" ) )) # Ptr |-> (power))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def digits_sum_init_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) ,
  (((power + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg power 1 20)
  ** (intArray.undef_full dp 200)
|--
  EX power_l : (List Int),
  “ (1 <= 1) ” &&
  “ (1 <= 20) ” &&
  “ (((@Zlength Int) (power_l)) = 1) ” &&
  “ (PowerPrefix power_l 1) ”
  &&  (intArray.undef_full dp 200)
  ** (intArray.seg power (0 : Int) 1 power_l)
  ** (intArray.undef_seg power 1 20)
) ∨
(
forall (power : Int) ,
forall (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) ,
  (((power + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  EX power_l : (List Int),
  “ (1 <= 1) ” &&
  “ (1 <= 20) ” &&
  “ (((@Zlength Int) (power_l)) = 1) ” &&
  “ (PowerPrefix power_l 1) ”
  &&  (intArray.seg power (0 : Int) 1 power_l)
)

noncomputable def digits_sum_init_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) (i + 1) (power_l ++ ((signed_last_nbits ((Z.rem ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) 1000000007)) (32)) :: (@List.nil Int))))
  ** (intArray.undef_seg power (i + 1) 20)
  ** (intArray.undef_full dp 200)
|--
  EX power_l_2 : (List Int),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= 20) ” &&
  “ (((@Zlength Int) (power_l_2)) = (i + 1)) ” &&
  “ (PowerPrefix power_l_2 (i + 1)) ”
  &&  (intArray.undef_full dp 200)
  ** (intArray.seg power (0 : Int) (i + 1) power_l_2)
  ** (intArray.undef_seg power (i + 1) 20)
) ∨
(
forall (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  TT && emp 
|--
  “ (PowerPrefix (power_l ++ ((signed_last_nbits ((Z.rem ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) 1000000007)) (32)) :: (@List.nil Int))) (i + 1)) ” &&
  “ (((@Zlength Int) ((power_l ++ ((signed_last_nbits ((Z.rem ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) 1000000007)) (32)) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (PowerPrefix (power_l ++ ((signed_last_nbits ((Z.rem ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) 1000000007)) (32)) :: (@List.nil Int))) (i + 1))

noncomputable def digits_sum_init_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (((@Zlength Int) ((power_l ++ ((signed_last_nbits ((Z.rem ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int)) * 10) 1000000007)) (32)) :: (@List.nil Int))))) = (i + 1))

noncomputable def digits_sum_init_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.undef_full dp 200)
  ** (intArray.seg power (0 : Int) i power_l)
  ** (intArray.undef_seg power i 20)
|--
  EX dp_l : (List Int), EX power_l_2 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 20) ” &&
  “ (((@Zlength Int) (dp_l)) = ((0 : Int) * 10)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.seg dp (0 : Int) ((0 : Int) * 10) dp_l)
  ** (intArray.undef_seg dp ((0 : Int) * 10) 200)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.undef_full dp 200)
|--
  EX dp_l : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 20) ” &&
  “ (((@Zlength Int) (dp_l)) = ((0 : Int) * 10)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ (PowerTable power_l) ”
  &&  (intArray.seg dp (0 : Int) ((0 : Int) * 10) dp_l)
  ** (intArray.undef_seg dp ((0 : Int) * 10) 200)
)

noncomputable def digits_sum_init_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = (i * 10))) (PreH5 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH6 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) (i * 10) dp_l)
  ** (intArray.undef_seg dp (i * 10) 200)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = ((i * 10) + (0 : Int))) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l_2) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.seg dp (0 : Int) ((i * 10) + (0 : Int)) dp_l_2)
  ** (intArray.undef_seg dp ((i * 10) + (0 : Int)) 200)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = (i * 10))) (PreH5 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH6 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) (i * 10) dp_l)
|--
  EX dp_l_2 : (List Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = ((i * 10) + (0 : Int))) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l_2) ” &&
  “ (PowerTable power_l) ”
  &&  (intArray.seg dp (0 : Int) ((i * 10) + (0 : Int)) dp_l_2)
)

noncomputable def digits_sum_init_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) (((i * 10) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg dp (((i * 10) + j) + 1) 200)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = ((i * 10) + (j + 1))) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l_2) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.seg dp (0 : Int) ((i * 10) + (j + 1)) dp_l_2)
  ** (intArray.undef_seg dp ((i * 10) + (j + 1)) 200)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) (((i * 10) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX dp_l_2 : (List Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = ((i * 10) + (j + 1))) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l_2) ” &&
  “ (PowerTable power_l) ”
  &&  (intArray.seg dp (0 : Int) ((i * 10) + (j + 1)) dp_l_2)
)

noncomputable def digits_sum_init_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 20) ” &&
  “ (((@Zlength Int) (dp_l_2)) = ((i + 1) * 10)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l_2) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.seg dp (0 : Int) ((i + 1) * 10) dp_l_2)
  ** (intArray.undef_seg dp ((i + 1) * 10) 200)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
|--
  EX dp_l_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 20) ” &&
  “ (((@Zlength Int) (dp_l_2)) = ((i + 1) * 10)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l_2) ” &&
  “ (PowerTable power_l) ”
  &&  (intArray.seg dp (0 : Int) ((i + 1) * 10) dp_l_2)
)

noncomputable def digits_sum_init_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = (i * 10))) (PreH5 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH6 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) (i * 10) dp_l)
  ** (intArray.undef_seg dp (i * 10) 200)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = 200) ” &&
  “ (DigitDPBaseProgress dp_l_2 (0 : Int)) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = (i * 10))) (PreH5 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH6 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPBaseProgress dp_l (0 : Int)) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = (i * 10))) (PreH5 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH6 : (PowerTable power_l)) ,
  (DigitDPBaseProgress dp_l (0 : Int))

noncomputable def digits_sum_init_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  (intArray.full dp 200 ((@replace_Znth Int) ((10 + j)) (j) (dp_l)))
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = 200) ” &&
  “ (DigitDPBaseProgress dp_l_2 (j + 1)) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPBaseProgress ((@replace_Znth Int) ((10 + j)) (j) (dp_l)) (j + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((10 + j)) (j) (dp_l)))) = 200) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  (DigitDPBaseProgress ((@replace_Znth Int) ((10 + j)) (j) (dp_l)) (j + 1))

noncomputable def digits_sum_init_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((10 + j)) (j) (dp_l)))) = 200)

noncomputable def digits_sum_init_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ (2 <= 2) ” &&
  “ (2 <= 20) ” &&
  “ (((@Zlength Int) (dp_l_2)) = 200) ” &&
  “ (DigitDPOuterProgress dp_l_2 2) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPOuterProgress dp_l 2) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  (DigitDPOuterProgress dp_l 2)

noncomputable def digits_sum_init_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i)) (PreH6 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ (2 <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = 200) ” &&
  “ (DigitDPRowProgress dp_l_2 i (0 : Int)) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i)) (PreH6 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPRowProgress dp_l i (0 : Int)) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i)) (PreH6 : (PowerTable power_l)) ,
  (DigitDPRowProgress dp_l i (0 : Int))

noncomputable def digits_sum_init_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ (2 <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = 200) ” &&
  “ (DigitDPCellProgress dp_l_2 i j (0 : Int)) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPCellProgress dp_l i j (0 : Int)) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  (DigitDPCellProgress dp_l i j (0 : Int))

noncomputable def digits_sum_init_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 ((@replace_Znth Int) (((i * 10) + j)) ((signed_last_nbits ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)) (32))) (dp_l)))
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ (2 <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = 200) ” &&
  “ (DigitDPCellProgress dp_l_2 i j (k + 1)) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPCellProgress ((@replace_Znth Int) (((i * 10) + j)) ((signed_last_nbits ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)) (32))) (dp_l)) i j (k + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((i * 10) + j)) ((signed_last_nbits ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)) (32))) (dp_l)))) = 200) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (DigitDPCellProgress ((@replace_Znth Int) (((i * 10) + j)) ((signed_last_nbits ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)) (32))) (dp_l)) i j (k + 1))

noncomputable def digits_sum_init_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((i * 10) + j)) ((signed_last_nbits ((Z.rem ((Znth ((i * 10) + j) dp_l (0 : Int)) + (Z.rem ((Znth (((i - 1) * 10) + k) dp_l (0 : Int)) + (Z.rem ((Znth (i - 2) power_l (0 : Int)) * j) 1000000007)) 1000000007)) 1000000007)) (32))) (dp_l)))) = 200)

noncomputable def digits_sum_init_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ (2 <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 10) ” &&
  “ (((@Zlength Int) (dp_l_2)) = 200) ” &&
  “ (DigitDPRowProgress dp_l_2 i (j + 1)) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPRowProgress dp_l i (j + 1)) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (DigitDPRowProgress dp_l i (j + 1))

noncomputable def digits_sum_init_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= 20) ” &&
  “ (((@Zlength Int) (dp_l_2)) = 200) ” &&
  “ (DigitDPOuterProgress dp_l_2 (i + 1)) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPOuterProgress dp_l (i + 1)) ”
  &&  emp
)

noncomputable def digits_sum_init_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = 200)) (PreH7 : (DigitDPRowProgress dp_l i j)) (PreH8 : (PowerTable power_l)) ,
  (DigitDPOuterProgress dp_l (i + 1))

noncomputable def digits_sum_init_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i)) (PreH6 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  EX dp_l_2 : (List Int), EX power_l_2 : (List Int),
  “ (DigitDPTable dp_l_2) ” &&
  “ (PowerTable power_l_2) ”
  &&  (intArray.full dp 200 dp_l_2)
  ** (intArray.full power 20 power_l_2)
) ∨
(
forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i)) (PreH6 : (PowerTable power_l)) ,
  TT && emp 
|--
  “ (DigitDPTable dp_l) ”
  &&  emp
)

noncomputable def digits_sum_init_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (2 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPOuterProgress dp_l i)) (PreH6 : (PowerTable power_l)) ,
  (DigitDPTable dp_l)

noncomputable def digits_sum_init_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) ,
  (intArray.undef_full dp 200)
  ** (intArray.undef_full power 20)
|--
  (((power + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg power 1 20)
  ** (intArray.undef_full dp 200)

noncomputable def digits_sum_init_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.undef_full dp 200)
  ** (intArray.seg power (0 : Int) i power_l)
  ** (intArray.undef_seg power i 20)
|--
  “ (i < 20) ” &&
  “ (1 <= i) ” &&
  “ (i <= 20) ” &&
  “ (((@Zlength Int) (power_l)) = i) ” &&
  “ (PowerPrefix power_l i) ”
  &&  (((power + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth ((i - 1) - (0 : Int)) power_l (0 : Int))))
  ** (intArray.missing_i power (i - 1) (0 : Int) i power_l)
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)

noncomputable def digits_sum_init_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (power_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= i)) (PreH3 : (i <= 20)) (PreH4 : (((@Zlength Int) (power_l)) = i)) (PreH5 : (PowerPrefix power_l i)) ,
  (intArray.seg power (0 : Int) i power_l)
  ** (intArray.undef_full dp 200)
  ** (intArray.undef_seg power i 20)
|--
  “ (i < 20) ” &&
  “ (1 <= i) ” &&
  “ (i <= 20) ” &&
  “ (((@Zlength Int) (power_l)) = i) ” &&
  “ (PowerPrefix power_l i) ”
  &&  (((power + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg power (i + 1) 20)
  ** (intArray.seg power (0 : Int) i power_l)
  ** (intArray.undef_full dp 200)

noncomputable def digits_sum_init_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= 10)) (PreH6 : (((@Zlength Int) (dp_l)) = ((i * 10) + j))) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH8 : (PowerTable power_l)) ,
  (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.undef_seg dp ((i * 10) + j) 200)
  ** (intArray.full power 20 power_l)
|--
  “ (j < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= 10) ” &&
  “ (((@Zlength Int) (dp_l)) = ((i * 10) + j)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ (PowerTable power_l) ”
  &&  (((dp + (((i * 10) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg dp (((i * 10) + j) + 1) 200)
  ** (intArray.seg dp (0 : Int) ((i * 10) + j) dp_l)
  ** (intArray.full power 20 power_l)

noncomputable def digits_sum_init_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (j : Int) ,
forall (PreH1 : (j < 10)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 10)) (PreH4 : (((@Zlength Int) (dp_l)) = 200)) (PreH5 : (DigitDPBaseProgress dp_l j)) (PreH6 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (j < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= 10) ” &&
  “ (((@Zlength Int) (dp_l)) = 200) ” &&
  “ (DigitDPBaseProgress dp_l j) ” &&
  “ (PowerTable power_l) ”
  &&  (((dp + ((10 + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dp (10 + j) (0 : Int) 200 dp_l)
  ** (intArray.full power 20 power_l)

noncomputable def digits_sum_init_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (k < 10) ” &&
  “ (2 <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 10) ” &&
  “ (((@Zlength Int) (dp_l)) = 200) ” &&
  “ (DigitDPCellProgress dp_l i j k) ” &&
  “ (PowerTable power_l) ”
  &&  (((power + ((i - 2) * sizeof(INT)))) # Int |-> ((Znth (i - 2) power_l (0 : Int))))
  ** (intArray.missing_i power (i - 2) (0 : Int) 20 power_l)
  ** (intArray.full dp 200 dp_l)

noncomputable def digits_sum_init_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full power 20 power_l)
  ** (intArray.full dp 200 dp_l)
|--
  “ (k < 10) ” &&
  “ (2 <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 10) ” &&
  “ (((@Zlength Int) (dp_l)) = 200) ” &&
  “ (DigitDPCellProgress dp_l i j k) ” &&
  “ (PowerTable power_l) ”
  &&  (((dp + ((((i - 1) * 10) + k) * sizeof(INT)))) # Int |-> ((Znth (((i - 1) * 10) + k) dp_l (0 : Int))))
  ** (intArray.missing_i dp (((i - 1) * 10) + k) (0 : Int) 200 dp_l)
  ** (intArray.full power 20 power_l)

noncomputable def digits_sum_init_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (k < 10) ” &&
  “ (2 <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 10) ” &&
  “ (((@Zlength Int) (dp_l)) = 200) ” &&
  “ (DigitDPCellProgress dp_l i j k) ” &&
  “ (PowerTable power_l) ”
  &&  (((dp + (((i * 10) + j) * sizeof(INT)))) # Int |-> ((Znth ((i * 10) + j) dp_l (0 : Int))))
  ** (intArray.missing_i dp ((i * 10) + j) (0 : Int) 200 dp_l)
  ** (intArray.full power 20 power_l)

noncomputable def digits_sum_init_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp : Int) (power : Int) (dp_l : (List Int)) (power_l : (List Int)) (i : Int) (j : Int) (k : Int) ,
forall (PreH1 : (k < 10)) (PreH2 : (2 <= i)) (PreH3 : (i < 20)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j < 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 10)) (PreH8 : (((@Zlength Int) (dp_l)) = 200)) (PreH9 : (DigitDPCellProgress dp_l i j k)) (PreH10 : (PowerTable power_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full power 20 power_l)
|--
  “ (k < 10) ” &&
  “ (2 <= i) ” &&
  “ (i < 20) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 10) ” &&
  “ (((@Zlength Int) (dp_l)) = 200) ” &&
  “ (DigitDPCellProgress dp_l i j k) ” &&
  “ (PowerTable power_l) ”
  &&  (((dp + (((i * 10) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dp ((i * 10) + j) (0 : Int) 200 dp_l)
  ** (intArray.full power 20 power_l)

noncomputable def prefix_digits_sum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (DigitDPTable dp_l)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (DigitDPTable dp_l)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (DigitDPTable dp_l)) ,
  ((( &( "power_ll" ) )) # Int64 |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (DigitDPTable dp_l)) ,
  ((( &( "power_ll" ) )) # Int64 |-> (1))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) ,
forall (PreH1 : (x < 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  ((( &( "power_ll" ) )) # Int64 |-> (1))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) ,
forall (PreH1 : (x >= 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "power_ll" ) )) # Int64 |-> (1))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (m = (0 : Int))) (PreH4 : (ans = (0 : Int))) (PreH5 : (power_ll = 1)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 20)) (PreH8 : (((@Zlength Int) (digits_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH10 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.seg digits (0 : Int) i digits_l)
  ** (intArray.undef_seg digits i 20)
|--
  “ (20 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 20) ”

noncomputable def prefix_digits_sum_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.seg digits (0 : Int) i digits_l)
  ** (intArray.undef_seg digits i 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  (intArray.seg digits (0 : Int) (i + 1) (digits_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg digits (i + 1) 20)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prefix_digits_sum_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  (intArray.seg digits (0 : Int) (i + 1) (digits_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg digits (i + 1) 20)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dp 200 dp_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def prefix_digits_sum_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((tmpx ≠ (-9223372036854775808)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def prefix_digits_sum_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  (intArray.full digits 20 ((@replace_Znth Int) ((m + 1)) ((signed_last_nbits ((Z.rem tmpx 10)) (32))) (digits_l)))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((tmpx ≠ (-9223372036854775808)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  (intArray.full digits 20 ((@replace_Znth Int) ((m + 1)) ((signed_last_nbits ((Z.rem tmpx 10)) (32))) (digits_l)))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** (intArray.full dp 200 dp_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def prefix_digits_sum_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx = (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((power_ll * 10) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (power_ll * 10)) ”
) ∨
(
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((power_ll * 10) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (power_ll * 10)) ”
)

noncomputable def prefix_digits_sum_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((power_ll * 10) <= 9223372036854775807) ”

noncomputable def prefix_digits_sum_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((-9223372036854775808) <= (power_ll * 10)) ”

noncomputable def prefix_digits_sum_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def prefix_digits_sum_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "power_ll" ) )) # Int64 |-> ((power_ll * 10)))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def prefix_digits_sum_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "power_ll" ) )) # Int64 |-> ((power_ll * 10)))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (tmpx : Int) (i : Int) (m : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (tmpx = (0 : Int))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= m)) (PreH6 : (m <= 19)) (PreH7 : ((0 : Int) <= ans)) (PreH8 : (ans < 1000000007)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (AccumulatedDigitSumCorrect x i ans)) (PreH13 : (OuterDigitPositionPower i power_ll)) (PreH14 : (DigitDPTable dp_l)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (tmpx : Int) (i : Int) (m : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Int) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH12 : (ExtractedDigitCount x m)) (PreH13 : (AccumulatedDigitSumCorrect x i ans)) (PreH14 : (OuterDigitPositionPower i power_ll)) (PreH15 : (DigitDPTable dp_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
|--
  “ (((ans + (Znth ((i * 10) + j) dp_l (0 : Int))) ≠ (INT_MIN)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
|--
  “ ((ans + (Znth ((i * 10) + j) dp_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans + (Znth ((i * 10) + j) dp_l (0 : Int)))) ”
) ∨
(
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
|--
  “ ((ans + (Znth ((i * 10) + j) dp_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans + (Znth ((i * 10) + j) dp_l (0 : Int)))) ”
)

noncomputable def prefix_digits_sum_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
|--
  “ ((ans + (Znth ((i * 10) + j) dp_l (0 : Int))) <= INT_MAX) ”

noncomputable def prefix_digits_sum_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
|--
  “ ((INT_MIN) <= (ans + (Znth ((i * 10) + j) dp_l (0 : Int)))) ”

noncomputable def prefix_digits_sum_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((i * 10) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * 10) + j)) ”

noncomputable def prefix_digits_sum_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((i * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * 10)) ”

noncomputable def prefix_digits_sum_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def prefix_digits_sum_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def prefix_digits_sum_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> ((Z.rem (ans + (Znth ((i * 10) + j) dp_l (0 : Int))) 1000000007)))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def prefix_digits_sum_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> ((Z.rem (ans + (Znth ((i * 10) + j) dp_l (0 : Int))) 1000000007)))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "current_digit" ) )) # Int64 |->_)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((Z.quot x power_ll) ≠ (-9223372036854775808)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "current_digit" ) )) # Int64 |->_)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((x ≠ (-9223372036854775808)) ∨ (power_ll ≠ (-1))) ” &&
  “ (power_ll ≠ (0 : Int)) ”
) ∨
(
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "current_digit" ) )) # Int64 |->_)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((x ≠ (-9223372036854775808)) ∨ (power_ll ≠ (-1))) ” &&
  “ (power_ll ≠ (0 : Int)) ”
)

noncomputable def prefix_digits_sum_safety_wit_33_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "current_digit" ) )) # Int64 |->_)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((x ≠ (-9223372036854775808)) ∨ (power_ll ≠ (-1))) ”

noncomputable def prefix_digits_sum_safety_wit_33_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "current_digit" ) )) # Int64 |->_)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (power_ll ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "current_digit" ) )) # Int64 |->_)
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def prefix_digits_sum_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((((Z.rem x power_ll) + 1) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((Z.rem x power_ll) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem x power_ll) + 1)) ”
) ∨
(
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((Z.rem x power_ll) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem x power_ll) + 1)) ”
)

noncomputable def prefix_digits_sum_safety_wit_36_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((Z.rem x power_ll) + 1) <= 9223372036854775807) ”

noncomputable def prefix_digits_sum_safety_wit_36_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((-9223372036854775808) <= ((Z.rem x power_ll) + 1)) ”

noncomputable def prefix_digits_sum_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((x ≠ (-9223372036854775808)) ∨ (power_ll ≠ (-1))) ” &&
  “ (power_ll ≠ (0 : Int)) ”
) ∨
(
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((x ≠ (-9223372036854775808)) ∨ (power_ll ≠ (-1))) ” &&
  “ (power_ll ≠ (0 : Int)) ”
)

noncomputable def prefix_digits_sum_safety_wit_37_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((x ≠ (-9223372036854775808)) ∨ (power_ll ≠ (-1))) ”

noncomputable def prefix_digits_sum_safety_wit_37_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (power_ll ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "lower_digits" ) )) # Int64 |->_)
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def prefix_digits_sum_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10))) ”
) ∨
(
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10))) ”
)

noncomputable def prefix_digits_sum_safety_wit_41_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) <= 9223372036854775807) ”

noncomputable def prefix_digits_sum_safety_wit_41_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10))) ”

noncomputable def prefix_digits_sum_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "moving" ) )) # Int64 |->_)
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def prefix_digits_sum_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "new_ans" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)))
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (((ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) ≠ (-9223372036854775808)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "new_ans" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)))
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007))) ”
) ∨
(
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "new_ans" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)))
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007))) ”
)

noncomputable def prefix_digits_sum_safety_wit_44_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "new_ans" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)))
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) <= 9223372036854775807) ”

noncomputable def prefix_digits_sum_safety_wit_44_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "new_ans" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)))
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((-9223372036854775808) <= (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007))) ”

noncomputable def prefix_digits_sum_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((( &( "new_ans" ) )) # Int64 |->_)
  ** ((( &( "moving" ) )) # Int64 |-> ((Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)))
  ** ((( &( "lower_digits" ) )) # Int64 |-> ((Z.rem ((Z.rem x power_ll) + 1) 1000000007)))
  ** ((( &( "current_digit" ) )) # Int64 |-> ((Z.rem (Z.quot x power_ll) 10)))
  ** (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def prefix_digits_sum_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> ((signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32))))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((power_ll ≠ (-9223372036854775808)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def prefix_digits_sum_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> ((signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32))))
  ** ((( &( "power_ll" ) )) # Int64 |-> (power_ll))
  ** (intArray.full dp 200 dp_l)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def prefix_digits_sum_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> ((signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32))))
  ** ((( &( "power_ll" ) )) # Int64 |-> ((Z.quot power_ll 10)))
  ** (intArray.full dp 200 dp_l)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def prefix_digits_sum_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "tmpx" ) )) # Int64 |-> (tmpx))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "ans" ) )) # Int |-> ((signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32))))
  ** ((( &( "power_ll" ) )) # Int64 |-> ((Z.quot power_ll 10)))
  ** (intArray.full dp 200 dp_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def prefix_digits_sum_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) ,
forall (PreH1 : (x >= 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
|--
  EX digits_l : (List Int),
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (1 = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 20) ” &&
  “ (((@Zlength Int) (digits_l)) = (0 : Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.seg digits (0 : Int) (0 : Int) digits_l)
  ** (intArray.undef_seg digits (0 : Int) 20)
) ∨
(
forall (dp_l : (List Int)) (x : Int) ,
forall (PreH1 : (x >= 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) ,
forall (PreH1 : (x >= 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int))

noncomputable def prefix_digits_sum_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) ,
forall (PreH1 : (x >= 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def prefix_digits_sum_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  (intArray.seg digits (0 : Int) (i + 1) (digits_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg digits (i + 1) 20)
  ** (intArray.full dp 200 dp_l)
|--
  EX digits_l_2 : (List Int),
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (m = (0 : Int)) ” &&
  “ (ans = (0 : Int)) ” &&
  “ (power_ll = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 20) ” &&
  “ (((@Zlength Int) (digits_l_2)) = (i + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l_2) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.seg digits (0 : Int) (i + 1) digits_l_2)
  ** (intArray.undef_seg digits (i + 1) 20)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (digits_l ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((digits_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (digits_l ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def prefix_digits_sum_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  (((@Zlength Int) ((digits_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1))

noncomputable def prefix_digits_sum_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.seg digits (0 : Int) i digits_l)
  ** (intArray.undef_seg digits i 20)
|--
  EX digits_l_2 : (List Int),
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (ans = (0 : Int)) ” &&
  “ (power_ll = 1) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 19) ” &&
  “ (x >= (0 : Int)) ” &&
  “ ((x ≠ (0 : Int)) -> (m < 19)) ” &&
  “ ((x = (0 : Int)) -> (1 <= m)) ” &&
  “ ((x = (0 : Int)) -> (ExtractedDigitCount x m)) ” &&
  “ (((@Zlength Int) (digits_l_2)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l_2 m x) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l_2)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  “ (ExtractedDigitBuffer x digits_l (0 : Int) x) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i >= 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  (ExtractedDigitBuffer x digits_l (0 : Int) x)

noncomputable def prefix_digits_sum_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  (intArray.full digits 20 ((@replace_Znth Int) ((m + 1)) ((signed_last_nbits ((Z.rem tmpx 10)) (32))) (digits_l)))
  ** (intArray.full dp 200 dp_l)
|--
  EX digits_l_2 : (List Int),
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (ans = (0 : Int)) ” &&
  “ (power_ll = 1) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= 19) ” &&
  “ ((Z.quot tmpx 10) >= (0 : Int)) ” &&
  “ (((Z.quot tmpx 10) ≠ (0 : Int)) -> ((m + 1) < 19)) ” &&
  “ (((Z.quot tmpx 10) = (0 : Int)) -> (1 <= (m + 1))) ” &&
  “ (((Z.quot tmpx 10) = (0 : Int)) -> (ExtractedDigitCount x (m + 1))) ” &&
  “ (((@Zlength Int) (digits_l_2)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l_2 (m + 1) (Z.quot tmpx 10)) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l_2)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (ExtractedDigitBuffer x ((@replace_Znth Int) ((m + 1)) ((signed_last_nbits ((Z.rem tmpx 10)) (32))) (digits_l)) (m + 1) (Z.quot tmpx 10)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((m + 1)) ((signed_last_nbits ((Z.rem tmpx 10)) (32))) (digits_l)))) = 20) ” &&
  “ (((Z.quot tmpx 10) = (0 : Int)) -> (ExtractedDigitCount x (m + 1))) ” &&
  “ (((Z.quot tmpx 10) ≠ (0 : Int)) -> ((m + 1) < 19)) ” &&
  “ ((Z.quot tmpx 10) >= (0 : Int)) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  (ExtractedDigitBuffer x ((@replace_Znth Int) ((m + 1)) ((signed_last_nbits ((Z.rem tmpx 10)) (32))) (digits_l)) (m + 1) (Z.quot tmpx 10))

noncomputable def prefix_digits_sum_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((m + 1)) ((signed_last_nbits ((Z.rem tmpx 10)) (32))) (digits_l)))) = 20)

noncomputable def prefix_digits_sum_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  (((Z.quot tmpx 10) = (0 : Int)) -> (ExtractedDigitCount x (m + 1)))

noncomputable def prefix_digits_sum_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  (((Z.quot tmpx 10) ≠ (0 : Int)) -> ((m + 1) < 19))

noncomputable def prefix_digits_sum_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  ((Z.quot tmpx 10) >= (0 : Int))

noncomputable def prefix_digits_sum_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx = (0 : Int))) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  EX digits_l_2 : (List Int),
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (ans = (0 : Int)) ” &&
  “ (tmpx = (0 : Int)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= m) ” &&
  “ (m <= 19) ” &&
  “ (((@Zlength Int) (digits_l_2)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l_2 m (0 : Int)) ” &&
  “ (ExtractedDigitCount x m) ” &&
  “ (DigitPositionPower 1 power_ll) ” &&
  “ (AccumulatedDigitSumCorrect x m ans) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l_2)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx = (0 : Int))) ,
  TT && emp 
|--
  “ (AccumulatedDigitSumCorrect x m (0 : Int)) ” &&
  “ (DigitPositionPower 1 1) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx = (0 : Int))) ,
  (AccumulatedDigitSumCorrect x m (0 : Int))

noncomputable def prefix_digits_sum_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx = (0 : Int))) ,
  (DigitPositionPower 1 1)

noncomputable def prefix_digits_sum_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  EX digits_l_2 : (List Int),
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (ans = (0 : Int)) ” &&
  “ (tmpx = (0 : Int)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (m <= 19) ” &&
  “ (((@Zlength Int) (digits_l_2)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l_2 m (0 : Int)) ” &&
  “ (ExtractedDigitCount x m) ” &&
  “ (DigitPositionPower (i + 1) (power_ll * 10)) ” &&
  “ (AccumulatedDigitSumCorrect x m ans) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l_2)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  “ (DigitPositionPower (i + 1) (power_ll * 10)) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  (DigitPositionPower (i + 1) (power_ll * 10))

noncomputable def prefix_digits_sum_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  EX digits_l_2 : (List Int),
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (tmpx = (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= m) ” &&
  “ (m <= 19) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1000000007) ” &&
  “ (((@Zlength Int) (digits_l_2)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l_2 m (0 : Int)) ” &&
  “ (ExtractedDigitCount x m) ” &&
  “ (AccumulatedDigitSumCorrect x m ans) ” &&
  “ (OuterDigitPositionPower m power_ll) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l_2)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  “ (OuterDigitPositionPower m power_ll) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (ans : Int) (tmpx : Int) (i : Int) (m : Int) (power_ll : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (ans = (0 : Int))) (PreH5 : (tmpx = (0 : Int))) (PreH6 : (1 <= i)) (PreH7 : (i <= m)) (PreH8 : (m <= 19)) (PreH9 : (((@Zlength Int) (digits_l)) = 20)) (PreH10 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH11 : (ExtractedDigitCount x m)) (PreH12 : (DigitPositionPower i power_ll)) (PreH13 : (AccumulatedDigitSumCorrect x m ans)) (PreH14 : (DigitDPTable dp_l)) ,
  (OuterDigitPositionPower m power_ll)

noncomputable def prefix_digits_sum_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (tmpx : Int) (i : Int) (m : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Int) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH12 : (ExtractedDigitCount x m)) (PreH13 : (AccumulatedDigitSumCorrect x i ans)) (PreH14 : (OuterDigitPositionPower i power_ll)) (PreH15 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  EX digits_l_2 : (List Int), EX answer_before : Int,
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (tmpx = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m) ” &&
  “ (m <= 19) ” &&
  “ ((0 : Int) <= (Znth i digits_l_2 (0 : Int))) ” &&
  “ ((Znth i digits_l_2 (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (Znth i digits_l_2 (0 : Int))) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1000000007) ” &&
  “ (((@Zlength Int) (digits_l_2)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l_2 m (0 : Int)) ” &&
  “ (ExtractedDigitCount x m) ” &&
  “ (InnerCandidateDigitProgress dp_l i (0 : Int) answer_before ans) ” &&
  “ (AccumulatedDigitSumCorrect x i answer_before) ” &&
  “ (OuterDigitPositionPower i power_ll) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l_2)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (tmpx : Int) (i : Int) (m : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Int) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH12 : (ExtractedDigitCount x m)) (PreH13 : (AccumulatedDigitSumCorrect x i ans)) (PreH14 : (OuterDigitPositionPower i power_ll)) (PreH15 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  EX answer_before : Int,
  “ (1 <= i) ” &&
  “ ((0 : Int) <= (Znth i digits_l (0 : Int))) ” &&
  “ ((Znth i digits_l (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (Znth i digits_l (0 : Int))) ” &&
  “ (InnerCandidateDigitProgress dp_l i (0 : Int) answer_before ans) ” &&
  “ (AccumulatedDigitSumCorrect x i answer_before) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  EX digits_l_2 : (List Int), EX answer_before_2 : Int,
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (tmpx = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m) ” &&
  “ (m <= 19) ” &&
  “ ((0 : Int) <= (Znth i digits_l_2 (0 : Int))) ” &&
  “ ((Znth i digits_l_2 (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (Znth i digits_l_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Z.rem (ans + (Znth ((i * 10) + j) dp_l (0 : Int))) 1000000007)) ” &&
  “ ((Z.rem (ans + (Znth ((i * 10) + j) dp_l (0 : Int))) 1000000007) < 1000000007) ” &&
  “ (((@Zlength Int) (digits_l_2)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l_2 m (0 : Int)) ” &&
  “ (ExtractedDigitCount x m) ” &&
  “ (InnerCandidateDigitProgress dp_l i (j + 1) answer_before_2 (Z.rem (ans + (Znth ((i * 10) + j) dp_l (0 : Int))) 1000000007)) ” &&
  “ (AccumulatedDigitSumCorrect x i answer_before_2) ” &&
  “ (OuterDigitPositionPower i power_ll) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l_2)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  EX answer_before_2 : Int,
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (Znth i digits_l (0 : Int))) ” &&
  “ ((0 : Int) <= (Z.rem (ans + (Znth ((i * 10) + j) dp_l (0 : Int))) 1000000007)) ” &&
  “ ((Z.rem (ans + (Znth ((i * 10) + j) dp_l (0 : Int))) 1000000007) < 1000000007) ” &&
  “ (InnerCandidateDigitProgress dp_l i (j + 1) answer_before_2 (Z.rem (ans + (Znth ((i * 10) + j) dp_l (0 : Int))) 1000000007)) ” &&
  “ (AccumulatedDigitSumCorrect x i answer_before_2) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** (intArray.full dp 200 dp_l)
|--
  EX digits_l_2 : (List Int),
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (tmpx = (0 : Int)) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= m) ” &&
  “ (m <= 19) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32)) < 1000000007) ” &&
  “ (((@Zlength Int) (digits_l_2)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l_2 m (0 : Int)) ” &&
  “ (ExtractedDigitCount x m) ” &&
  “ (AccumulatedDigitSumCorrect x (i - 1) (signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32))) ” &&
  “ (OuterDigitPositionPower (i - 1) (Z.quot power_ll 10)) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l_2)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  “ (OuterDigitPositionPower (i - 1) (Z.quot power_ll 10)) ” &&
  “ (AccumulatedDigitSumCorrect x (i - 1) (signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32)) < 1000000007) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32))) ”
  &&  emp
)

noncomputable def prefix_digits_sum_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (OuterDigitPositionPower (i - 1) (Z.quot power_ll 10))

noncomputable def prefix_digits_sum_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (AccumulatedDigitSumCorrect x (i - 1) (signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32)))

noncomputable def prefix_digits_sum_entail_wit_10_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32)) < 1000000007)

noncomputable def prefix_digits_sum_entail_wit_10_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j >= (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  ((0 : Int) <= (signed_last_nbits ((Z.rem (ans + (Z.rem ((Z.rem ((Z.rem x power_ll) + 1) 1000000007) * (Z.rem (Z.quot x power_ll) 10)) 1000000007)) 1000000007)) (32)))

noncomputable def prefix_digits_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (tmpx : Int) (i : Int) (m : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Int) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH12 : (ExtractedDigitCount x m)) (PreH13 : (AccumulatedDigitSumCorrect x i ans)) (PreH14 : (OuterDigitPositionPower i power_ll)) (PreH15 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ (PrefixDigitSum x ans) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
) ∨
(
forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (tmpx : Int) (i : Int) (m : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Int) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH12 : (ExtractedDigitCount x m)) (PreH13 : (AccumulatedDigitSumCorrect x i ans)) (PreH14 : (OuterDigitPositionPower i power_ll)) (PreH15 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  “ (PrefixDigitSum x ans) ”
  &&  emp
)

noncomputable def prefix_digits_sum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (digits_l : (List Int)) (tmpx : Int) (i : Int) (m : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= ans)) (PreH9 : (ans < 1000000007)) (PreH10 : (((@Zlength Int) (digits_l)) = 20)) (PreH11 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH12 : (ExtractedDigitCount x m)) (PreH13 : (AccumulatedDigitSumCorrect x i ans)) (PreH14 : (OuterDigitPositionPower i power_ll)) (PreH15 : (DigitDPTable dp_l)) ,
  (PrefixDigitSum x ans)

noncomputable def prefix_digits_sum_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) ,
forall (PreH1 : (x < 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
|--
  “ (PrefixDigitSum x (0 : Int)) ”
  &&  (intArray.full dp 200 dp_l)
  ** (intArray.undef_full digits 20)
) ∨
(
forall (dp_l : (List Int)) (x : Int) ,
forall (PreH1 : (x < 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  TT && emp 
|--
  “ (PrefixDigitSum x (0 : Int)) ”
  &&  emp
)

noncomputable def prefix_digits_sum_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) ,
forall (PreH1 : (x < 1)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (DigitDPTable dp_l)) ,
  (PrefixDigitSum x (0 : Int))

noncomputable def prefix_digits_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (m : Int) (ans : Int) (power_ll : Int) (i : Int) ,
forall (PreH1 : (i < 20)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (m = (0 : Int))) (PreH5 : (ans = (0 : Int))) (PreH6 : (power_ll = 1)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 20)) (PreH9 : (((@Zlength Int) (digits_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l)) (PreH11 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.seg digits (0 : Int) i digits_l)
  ** (intArray.undef_seg digits i 20)
|--
  “ (i < 20) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (m = (0 : Int)) ” &&
  “ (ans = (0 : Int)) ” &&
  “ (power_ll = 1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= 20) ” &&
  “ (((@Zlength Int) (digits_l)) = i) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) digits_l) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (((digits + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg digits (i + 1) 20)
  ** (intArray.full dp 200 dp_l)
  ** (intArray.seg digits (0 : Int) i digits_l)

noncomputable def prefix_digits_sum_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (ans : Int) (power_ll : Int) (m : Int) (tmpx : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (ans = (0 : Int))) (PreH4 : (power_ll = 1)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 19)) (PreH7 : (tmpx >= (0 : Int))) (PreH8 : ((tmpx ≠ (0 : Int)) -> (m < 19))) (PreH9 : ((tmpx = (0 : Int)) -> (1 <= m))) (PreH10 : ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m))) (PreH11 : (((@Zlength Int) (digits_l)) = 20)) (PreH12 : (ExtractedDigitBuffer x digits_l m tmpx)) (PreH13 : (DigitDPTable dp_l)) (PreH14 : (tmpx ≠ (0 : Int))) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (ans = (0 : Int)) ” &&
  “ (power_ll = 1) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 19) ” &&
  “ (tmpx >= (0 : Int)) ” &&
  “ ((tmpx ≠ (0 : Int)) -> (m < 19)) ” &&
  “ ((tmpx = (0 : Int)) -> (1 <= m)) ” &&
  “ ((tmpx = (0 : Int)) -> (ExtractedDigitCount x m)) ” &&
  “ (((@Zlength Int) (digits_l)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l m tmpx) ” &&
  “ (DigitDPTable dp_l) ” &&
  “ (tmpx ≠ (0 : Int)) ”
  &&  (((digits + ((m + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i digits (m + 1) (0 : Int) 20 digits_l)
  ** (intArray.full dp 200 dp_l)

noncomputable def prefix_digits_sum_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (tmpx = (0 : Int))) (PreH4 : (1 <= i)) (PreH5 : (i <= m)) (PreH6 : (m <= 19)) (PreH7 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH8 : ((Znth i digits_l (0 : Int)) < 10)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= (Znth i digits_l (0 : Int)))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans < 1000000007)) (PreH13 : (((@Zlength Int) (digits_l)) = 20)) (PreH14 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH15 : (ExtractedDigitCount x m)) (PreH16 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH17 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH18 : (OuterDigitPositionPower i power_ll)) (PreH19 : (DigitDPTable dp_l)) ,
  (intArray.full dp 200 dp_l)
  ** (intArray.full digits 20 digits_l)
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (tmpx = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m) ” &&
  “ (m <= 19) ” &&
  “ ((0 : Int) <= (Znth i digits_l (0 : Int))) ” &&
  “ ((Znth i digits_l (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (Znth i digits_l (0 : Int))) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1000000007) ” &&
  “ (((@Zlength Int) (digits_l)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l m (0 : Int)) ” &&
  “ (ExtractedDigitCount x m) ” &&
  “ (InnerCandidateDigitProgress dp_l i j answer_before ans) ” &&
  “ (AccumulatedDigitSumCorrect x i answer_before) ” &&
  “ (OuterDigitPositionPower i power_ll) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (((digits + (i * sizeof(INT)))) # Int |-> ((Znth i digits_l (0 : Int))))
  ** (intArray.missing_i digits i (0 : Int) 20 digits_l)
  ** (intArray.full dp 200 dp_l)

noncomputable def prefix_digits_sum_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dp_l : (List Int)) (x : Int) (dp : Int) (digits : Int) (digits_l : (List Int)) (answer_before : Int) (tmpx : Int) (i : Int) (m : Int) (j : Int) (ans : Int) (power_ll : Int) ,
forall (PreH1 : (j < (Znth i digits_l (0 : Int)))) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (tmpx = (0 : Int))) (PreH5 : (1 <= i)) (PreH6 : (i <= m)) (PreH7 : (m <= 19)) (PreH8 : ((0 : Int) <= (Znth i digits_l (0 : Int)))) (PreH9 : ((Znth i digits_l (0 : Int)) < 10)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= (Znth i digits_l (0 : Int)))) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans < 1000000007)) (PreH14 : (((@Zlength Int) (digits_l)) = 20)) (PreH15 : (ExtractedDigitBuffer x digits_l m (0 : Int))) (PreH16 : (ExtractedDigitCount x m)) (PreH17 : (InnerCandidateDigitProgress dp_l i j answer_before ans)) (PreH18 : (AccumulatedDigitSumCorrect x i answer_before)) (PreH19 : (OuterDigitPositionPower i power_ll)) (PreH20 : (DigitDPTable dp_l)) ,
  (intArray.full digits 20 digits_l)
  ** (intArray.full dp 200 dp_l)
|--
  “ (j < (Znth i digits_l (0 : Int))) ” &&
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (tmpx = (0 : Int)) ” &&
  “ (1 <= i) ” &&
  “ (i <= m) ” &&
  “ (m <= 19) ” &&
  “ ((0 : Int) <= (Znth i digits_l (0 : Int))) ” &&
  “ ((Znth i digits_l (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (Znth i digits_l (0 : Int))) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1000000007) ” &&
  “ (((@Zlength Int) (digits_l)) = 20) ” &&
  “ (ExtractedDigitBuffer x digits_l m (0 : Int)) ” &&
  “ (ExtractedDigitCount x m) ” &&
  “ (InnerCandidateDigitProgress dp_l i j answer_before ans) ” &&
  “ (AccumulatedDigitSumCorrect x i answer_before) ” &&
  “ (OuterDigitPositionPower i power_ll) ” &&
  “ (DigitDPTable dp_l) ”
  &&  (((dp + (((i * 10) + j) * sizeof(INT)))) # Int |-> ((Znth ((i * 10) + j) dp_l (0 : Int))))
  ** (intArray.missing_i dp ((i * 10) + j) (0 : Int) 200 dp_l)
  ** (intArray.full digits 20 digits_l)

noncomputable def interval_digits_sum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** (intArray.undef_full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200)
  ** (intArray.undef_full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def interval_digits_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** (intArray.undef_full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200)
  ** (intArray.undef_full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def interval_digits_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) ,
forall (PreH1 : (DigitDPTable dp_l)) (PreH2 : (PowerTable power_l)) (PreH3 : (1 <= x)) (PreH4 : (x <= y)) (PreH5 : (y <= 1000000000000000000)) ,
  ((( &( "ans1" ) )) # Int |->_)
  ** (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def interval_digits_sum_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) ,
forall (PreH1 : (DigitDPTable dp_l)) (PreH2 : (PowerTable power_l)) (PreH3 : (1 <= x)) (PreH4 : (x <= y)) (PreH5 : (y <= 1000000000000000000)) ,
  ((( &( "ans1" ) )) # Int |->_)
  ** (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def interval_digits_sum_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) (retval : Int) ,
forall (PreH1 : (PrefixDigitSum y retval)) (PreH2 : (DigitDPTable dp_l)) (PreH3 : (PowerTable power_l)) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)) ,
  ((( &( "ans2" ) )) # Int |->_)
  ** (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** ((( &( "ans1" ) )) # Int |-> (retval))
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((x - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x - 1)) ”

noncomputable def interval_digits_sum_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) (retval : Int) ,
forall (PreH1 : (PrefixDigitSum y retval)) (PreH2 : (DigitDPTable dp_l)) (PreH3 : (PowerTable power_l)) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)) ,
  ((( &( "ans2" ) )) # Int |->_)
  ** (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** ((( &( "ans1" ) )) # Int |-> (retval))
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def interval_digits_sum_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) (retval : Int) ,
forall (PreH1 : (PrefixDigitSum y retval)) (PreH2 : (DigitDPTable dp_l)) (PreH3 : (PowerTable power_l)) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)) ,
  ((( &( "ans2" ) )) # Int |->_)
  ** (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** ((( &( "ans1" ) )) # Int |-> (retval))
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def interval_digits_sum_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) (retval : Int) ,
forall (PreH1 : (PrefixDigitSum y retval)) (PreH2 : (DigitDPTable dp_l)) (PreH3 : (PowerTable power_l)) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)) ,
  ((( &( "ans2" ) )) # Int |->_)
  ** (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** ((( &( "ans1" ) )) # Int |-> (retval))
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def interval_digits_sum_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ ((((Z.rem (ans1 - ans2) 1000000007) + 1000000007) ≠ (INT_MIN)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def interval_digits_sum_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ (((Z.rem (ans1 - ans2) 1000000007) + 1000000007) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.rem (ans1 - ans2) 1000000007) + 1000000007)) ”
) ∨
(
forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ (((Z.rem (ans1 - ans2) 1000000007) + 1000000007) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.rem (ans1 - ans2) 1000000007) + 1000000007)) ”
)

noncomputable def interval_digits_sum_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ (((Z.rem (ans1 - ans2) 1000000007) + 1000000007) <= INT_MAX) ”

noncomputable def interval_digits_sum_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ ((INT_MIN) <= ((Z.rem (ans1 - ans2) 1000000007) + 1000000007)) ”

noncomputable def interval_digits_sum_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ (((ans1 - ans2) ≠ (INT_MIN)) ∨ (1000000007 ≠ (-1))) ” &&
  “ (1000000007 ≠ (0 : Int)) ”

noncomputable def interval_digits_sum_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ ((ans1 - ans2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans1 - ans2)) ”
) ∨
(
forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ ((ans1 - ans2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans1 - ans2)) ”
)

noncomputable def interval_digits_sum_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ ((ans1 - ans2) <= INT_MAX) ”

noncomputable def interval_digits_sum_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ ((INT_MIN) <= (ans1 - ans2)) ”

noncomputable def interval_digits_sum_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def interval_digits_sum_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def interval_digits_sum_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
  ** ((( &( "ans1" ) )) # Int |-> (ans1))
  ** ((( &( "ans2" ) )) # Int |-> (ans2))
  ** (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
|--
  “ (1000000007 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000007) ”

noncomputable def interval_digits_sum_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) ,
  (intArray.undef_full ( &( "digits" ) ) 20)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "dp" ) ) 200)
|--
  “ (1 <= x) ” &&
  “ (x <= y) ” &&
  “ (y <= 1000000000000000000) ”
  &&  (intArray.undef_full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200)
  ** (intArray.undef_full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
) ∨
(
forall (x : Int) (y : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) ,
  (intArray.undef_full ( &( "digits" ) ) 20)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "dp" ) ) 200)
|--
  (intArray.undef_full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200)
  ** (intArray.undef_full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
)

noncomputable def interval_digits_sum_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) ,
  (intArray.undef_full ( &( "digits" ) ) 20)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "dp" ) ) 200)
|--
  (intArray.undef_full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200)
  ** (intArray.undef_full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)

noncomputable def interval_digits_sum_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PrefixDigitSum (x - 1) retval_2)) (PreH2 : (PrefixDigitSum y retval)) (PreH3 : (DigitDPTable dp_l)) (PreH4 : (PowerTable power_l)) (PreH5 : (1 <= x)) (PreH6 : (x <= y)) (PreH7 : (y <= 1000000000000000000)) ,
  (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
|--
  “ (1 <= x) ” &&
  “ (x <= y) ” &&
  “ (y <= 1000000000000000000) ” &&
  “ (PrefixDigitSum y retval) ” &&
  “ (PrefixDigitSum (x - 1) retval_2) ”
  &&  (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
) ∨
(
forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PrefixDigitSum (x - 1) retval_2)) (PreH2 : (PrefixDigitSum y retval)) (PreH3 : (DigitDPTable dp_l)) (PreH4 : (PowerTable power_l)) (PreH5 : (1 <= x)) (PreH6 : (x <= y)) (PreH7 : (y <= 1000000000000000000)) ,
  (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
|--
  (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)
)

noncomputable def interval_digits_sum_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PrefixDigitSum (x - 1) retval_2)) (PreH2 : (PrefixDigitSum y retval)) (PreH3 : (DigitDPTable dp_l)) (PreH4 : (PowerTable power_l)) (PreH5 : (1 <= x)) (PreH6 : (x <= y)) (PreH7 : (y <= 1000000000000000000)) ,
  (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
|--
  (intArray.undef_full ( &( "dp" ) ) 200)
  ** (intArray.undef_full ( &( "power" ) ) 20)
  ** (intArray.undef_full ( &( "digits" ) ) 20)

noncomputable def interval_digits_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  TT && emp 
|--
  “ (IntervalDigitSum x y (Z.rem ((Z.rem (ans1 - ans2) 1000000007) + 1000000007) 1000000007)) ”
  &&  emp
) ∨
(
forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  TT && emp 
|--
  “ (IntervalDigitSum x y (Z.rem ((Z.rem (ans1 - ans2) 1000000007) + 1000000007) 1000000007)) ”
  &&  emp
)

noncomputable def interval_digits_sum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (ans1 : Int) (ans2 : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) (PreH4 : (PrefixDigitSum y ans1)) (PreH5 : (PrefixDigitSum (x - 1) ans2)) ,
  (IntervalDigitSum x y (Z.rem ((Z.rem (ans1 - ans2) 1000000007) + 1000000007) 1000000007))

noncomputable def interval_digits_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= y)) (PreH3 : (y <= 1000000000000000000)) ,
  (intArray.undef_full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200)
  ** (intArray.undef_full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
|--
  “ (1 <= x) ” &&
  “ (x <= y) ” &&
  “ (y <= 1000000000000000000) ”
  &&  (intArray.undef_full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200)
  ** (intArray.undef_full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)

noncomputable def interval_digits_sum_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) ,
forall (PreH1 : (DigitDPTable dp_l)) (PreH2 : (PowerTable power_l)) (PreH3 : (1 <= x)) (PreH4 : (x <= y)) (PreH5 : (y <= 1000000000000000000)) ,
  (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
|--
  “ ((0 : Int) <= y) ” &&
  “ (y <= 1000000000000000000) ” &&
  “ (DigitDPTable dp_l) ” &&
  “ (DigitDPTable dp_l) ” &&
  “ (PowerTable power_l) ” &&
  “ (1 <= x) ” &&
  “ (x <= y) ” &&
  “ (y <= 1000000000000000000) ”
  &&  (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)

noncomputable def interval_digits_sum_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (dp_l : (List Int)) (power_l : (List Int)) (retval : Int) ,
forall (PreH1 : (PrefixDigitSum y retval)) (PreH2 : (DigitDPTable dp_l)) (PreH3 : (PowerTable power_l)) (PreH4 : (1 <= x)) (PreH5 : (x <= y)) (PreH6 : (y <= 1000000000000000000)) ,
  (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)
|--
  “ ((0 : Int) <= (x - 1)) ” &&
  “ ((x - 1) <= 1000000000000000000) ” &&
  “ (DigitDPTable dp_l) ” &&
  “ (PrefixDigitSum y retval) ” &&
  “ (DigitDPTable dp_l) ” &&
  “ (PowerTable power_l) ” &&
  “ (1 <= x) ” &&
  “ (x <= y) ” &&
  “ (y <= 1000000000000000000) ”
  &&  (intArray.full (( &( "dp" ) ) + ((0 : Int) * sizeof(INT))) 200 dp_l)
  ** (intArray.undef_full (( &( "digits" ) ) + ((0 : Int) * sizeof(INT))) 20)
  ** (intArray.full (( &( "power" ) ) + ((0 : Int) * sizeof(INT))) 20 power_l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_digits_sum_init_safety_wit_1 : digits_sum_init_safety_wit_1 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_2 : digits_sum_init_safety_wit_2 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_3 : digits_sum_init_safety_wit_3 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_4 : digits_sum_init_safety_wit_4 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_5 : digits_sum_init_safety_wit_5 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_6 : digits_sum_init_safety_wit_6 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_7 : digits_sum_init_safety_wit_7 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_9 : digits_sum_init_safety_wit_9 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_10 : digits_sum_init_safety_wit_10 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_11 : digits_sum_init_safety_wit_11 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_12 : digits_sum_init_safety_wit_12 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_13 : digits_sum_init_safety_wit_13 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_14 : digits_sum_init_safety_wit_14 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_15 : digits_sum_init_safety_wit_15 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_16 : digits_sum_init_safety_wit_16 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_17 : digits_sum_init_safety_wit_17 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_18 : digits_sum_init_safety_wit_18 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_19 : digits_sum_init_safety_wit_19 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_20 : digits_sum_init_safety_wit_20 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_21 : digits_sum_init_safety_wit_21 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_22 : digits_sum_init_safety_wit_22 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_23 : digits_sum_init_safety_wit_23 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_24 : digits_sum_init_safety_wit_24 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_25 : digits_sum_init_safety_wit_25 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_26 : digits_sum_init_safety_wit_26 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_27 : digits_sum_init_safety_wit_27 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_28 : digits_sum_init_safety_wit_28 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_29 : digits_sum_init_safety_wit_29 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_30 : digits_sum_init_safety_wit_30 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_31 : digits_sum_init_safety_wit_31 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_32 : digits_sum_init_safety_wit_32 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_33 : digits_sum_init_safety_wit_33 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_34 : digits_sum_init_safety_wit_34 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_35 : digits_sum_init_safety_wit_35 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_36 : digits_sum_init_safety_wit_36 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_37 : digits_sum_init_safety_wit_37 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_38 : digits_sum_init_safety_wit_38 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_39 : digits_sum_init_safety_wit_39 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_41 : digits_sum_init_safety_wit_41 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_43 : digits_sum_init_safety_wit_43 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_44 : digits_sum_init_safety_wit_44 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_45 : digits_sum_init_safety_wit_45 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_46 : digits_sum_init_safety_wit_46 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_47 : digits_sum_init_safety_wit_47 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_48 : digits_sum_init_safety_wit_48 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_49 : digits_sum_init_safety_wit_49 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_50 : digits_sum_init_safety_wit_50 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_52 : digits_sum_init_safety_wit_52 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_53 : digits_sum_init_safety_wit_53 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_54 : digits_sum_init_safety_wit_54 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_55 : digits_sum_init_safety_wit_55 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_56 : digits_sum_init_safety_wit_56 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_57 : digits_sum_init_safety_wit_57 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_58 : digits_sum_init_safety_wit_58 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_59 : digits_sum_init_safety_wit_59 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_60 : digits_sum_init_safety_wit_60 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_61 : digits_sum_init_safety_wit_61 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_62 : digits_sum_init_safety_wit_62 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_63 : digits_sum_init_safety_wit_63 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_64 : digits_sum_init_safety_wit_64 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_1 : digits_sum_init_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_2 : digits_sum_init_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_3 : digits_sum_init_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_4 : digits_sum_init_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_5 : digits_sum_init_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_6 : digits_sum_init_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_7 : digits_sum_init_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_8 : digits_sum_init_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_digits_sum_init_partial_solve_wit_9 : digits_sum_init_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_1 : prefix_digits_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_2 : prefix_digits_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_3 : prefix_digits_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_4 : prefix_digits_sum_safety_wit_4 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_5 : prefix_digits_sum_safety_wit_5 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_6 : prefix_digits_sum_safety_wit_6 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_7 : prefix_digits_sum_safety_wit_7 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_8 : prefix_digits_sum_safety_wit_8 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_9 : prefix_digits_sum_safety_wit_9 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_10 : prefix_digits_sum_safety_wit_10 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_11 : prefix_digits_sum_safety_wit_11 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_12 : prefix_digits_sum_safety_wit_12 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_13 : prefix_digits_sum_safety_wit_13 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_14 : prefix_digits_sum_safety_wit_14 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_15 : prefix_digits_sum_safety_wit_15 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_16 : prefix_digits_sum_safety_wit_16 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_17 : prefix_digits_sum_safety_wit_17 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_19 : prefix_digits_sum_safety_wit_19 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_20 : prefix_digits_sum_safety_wit_20 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_21 : prefix_digits_sum_safety_wit_21 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_22 : prefix_digits_sum_safety_wit_22 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_23 : prefix_digits_sum_safety_wit_23 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_24 : prefix_digits_sum_safety_wit_24 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_26 : prefix_digits_sum_safety_wit_26 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_27 : prefix_digits_sum_safety_wit_27 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_28 : prefix_digits_sum_safety_wit_28 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_29 : prefix_digits_sum_safety_wit_29 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_30 : prefix_digits_sum_safety_wit_30 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_31 : prefix_digits_sum_safety_wit_31 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_32 : prefix_digits_sum_safety_wit_32 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_34 : prefix_digits_sum_safety_wit_34 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_35 : prefix_digits_sum_safety_wit_35 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_38 : prefix_digits_sum_safety_wit_38 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_39 : prefix_digits_sum_safety_wit_39 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_40 : prefix_digits_sum_safety_wit_40 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_42 : prefix_digits_sum_safety_wit_42 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_43 : prefix_digits_sum_safety_wit_43 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_45 : prefix_digits_sum_safety_wit_45 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_46 : prefix_digits_sum_safety_wit_46 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_47 : prefix_digits_sum_safety_wit_47 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_48 : prefix_digits_sum_safety_wit_48 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_49 : prefix_digits_sum_safety_wit_49 (programVariables := programVariables)
  proof_of_prefix_digits_sum_partial_solve_wit_1 : prefix_digits_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_prefix_digits_sum_partial_solve_wit_2 : prefix_digits_sum_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_prefix_digits_sum_partial_solve_wit_3 : prefix_digits_sum_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_prefix_digits_sum_partial_solve_wit_4 : prefix_digits_sum_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_1 : interval_digits_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_2 : interval_digits_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_3 : interval_digits_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_4 : interval_digits_sum_safety_wit_4 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_5 : interval_digits_sum_safety_wit_5 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_6 : interval_digits_sum_safety_wit_6 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_7 : interval_digits_sum_safety_wit_7 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_8 : interval_digits_sum_safety_wit_8 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_9 : interval_digits_sum_safety_wit_9 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_11 : interval_digits_sum_safety_wit_11 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_13 : interval_digits_sum_safety_wit_13 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_14 : interval_digits_sum_safety_wit_14 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_15 : interval_digits_sum_safety_wit_15 (programVariables := programVariables)
  proof_of_interval_digits_sum_partial_solve_wit_1 : interval_digits_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_interval_digits_sum_partial_solve_wit_2 : interval_digits_sum_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_interval_digits_sum_partial_solve_wit_3 : interval_digits_sum_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_8 : digits_sum_init_safety_wit_8 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_40 : digits_sum_init_safety_wit_40 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_42 : digits_sum_init_safety_wit_42 (programVariables := programVariables)
  proof_of_digits_sum_init_safety_wit_51 : digits_sum_init_safety_wit_51 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_1 : digits_sum_init_entail_wit_1 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_2 : digits_sum_init_entail_wit_2 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_3 : digits_sum_init_entail_wit_3 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_4 : digits_sum_init_entail_wit_4 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_5 : digits_sum_init_entail_wit_5 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_6 : digits_sum_init_entail_wit_6 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_7 : digits_sum_init_entail_wit_7 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_8 : digits_sum_init_entail_wit_8 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_9 : digits_sum_init_entail_wit_9 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_10 : digits_sum_init_entail_wit_10 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_11 : digits_sum_init_entail_wit_11 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_12 : digits_sum_init_entail_wit_12 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_13 : digits_sum_init_entail_wit_13 (programVariables := programVariables)
  proof_of_digits_sum_init_entail_wit_14 : digits_sum_init_entail_wit_14 (programVariables := programVariables)
  proof_of_digits_sum_init_return_wit_1 : digits_sum_init_return_wit_1 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_18 : prefix_digits_sum_safety_wit_18 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_25 : prefix_digits_sum_safety_wit_25 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_33 : prefix_digits_sum_safety_wit_33 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_36 : prefix_digits_sum_safety_wit_36 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_37 : prefix_digits_sum_safety_wit_37 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_41 : prefix_digits_sum_safety_wit_41 (programVariables := programVariables)
  proof_of_prefix_digits_sum_safety_wit_44 : prefix_digits_sum_safety_wit_44 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_1 : prefix_digits_sum_entail_wit_1 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_2 : prefix_digits_sum_entail_wit_2 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_3 : prefix_digits_sum_entail_wit_3 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_4 : prefix_digits_sum_entail_wit_4 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_5 : prefix_digits_sum_entail_wit_5 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_6 : prefix_digits_sum_entail_wit_6 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_7 : prefix_digits_sum_entail_wit_7 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_8 : prefix_digits_sum_entail_wit_8 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_9 : prefix_digits_sum_entail_wit_9 (programVariables := programVariables)
  proof_of_prefix_digits_sum_entail_wit_10 : prefix_digits_sum_entail_wit_10 (programVariables := programVariables)
  proof_of_prefix_digits_sum_return_wit_1 : prefix_digits_sum_return_wit_1 (programVariables := programVariables)
  proof_of_prefix_digits_sum_return_wit_2 : prefix_digits_sum_return_wit_2 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_10 : interval_digits_sum_safety_wit_10 (programVariables := programVariables)
  proof_of_interval_digits_sum_safety_wit_12 : interval_digits_sum_safety_wit_12 (programVariables := programVariables)
  proof_of_interval_digits_sum_entail_wit_1 : interval_digits_sum_entail_wit_1 (programVariables := programVariables)
  proof_of_interval_digits_sum_entail_wit_2 : interval_digits_sum_entail_wit_2 (programVariables := programVariables)
  proof_of_interval_digits_sum_return_wit_1 : interval_digits_sum_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_goal
