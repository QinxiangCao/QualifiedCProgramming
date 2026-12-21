import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P001_1031A_golden_plate_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) ,
forall (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) ,
forall (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |->_)
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((h - (4 * i)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (h - (4 * i))) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |->_)
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((4 * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (4 * i)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |->_)
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (4 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 4) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "W" ) )) # Int64 |->_)
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((w - (4 * i)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (w - (4 * i))) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "W" ) )) # Int64 |->_)
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((4 * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (4 * i)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "W" ) )) # Int64 |->_)
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (4 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 4) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |-> ((h - (4 * i))))
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4))) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |-> ((h - (4 * i))))
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |-> ((h - (4 * i))))
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((2 * ((w - (4 * i)) + (h - (4 * i)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * ((w - (4 * i)) + (h - (4 * i))))) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |-> ((h - (4 * i))))
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (((w - (4 * i)) + (h - (4 * i))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((w - (4 * i)) + (h - (4 * i)))) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |-> ((h - (4 * i))))
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "H" ) )) # Int64 |-> ((h - (4 * i))))
  ** ((( &( "W" ) )) # Int64 |-> ((w - (4 * i))))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (h : Int) (k : Int) ,
forall (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) ,
  TT && emp 
|--
  “ (3 <= w) ” &&
  “ (w <= 100) ” &&
  “ (3 <= h) ” &&
  “ (h <= 100) ” &&
  “ (1 <= k) ” &&
  “ (k <= 25) ” &&
  “ ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) = (((2 * (0 : Int)) * ((w + h) - 2)) - ((8 * (0 : Int)) * ((0 : Int) - 1)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10000) ”
  &&  emp
) ∨
(
forall (w : Int) (h : Int) (k : Int) ,
forall (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) ,
  TT && emp 
|--
  “ (k <= 25) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) ,
forall (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) ,
  (k <= 25)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  TT && emp 
|--
  “ (3 <= w) ” &&
  “ (w <= 100) ” &&
  “ (3 <= h) ” &&
  “ (h <= 100) ” &&
  “ (1 <= k) ” &&
  “ (k <= 25) ” &&
  “ ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ ((total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) = (((2 * (i + 1)) * ((w + h) - 2)) - ((8 * (i + 1)) * ((i + 1) - 1)))) ” &&
  “ ((0 : Int) <= (total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4))) ” &&
  “ ((total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) <= 10000) ”
  &&  emp
) ∨
(
forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  TT && emp 
|--
  “ (((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) <= 10000) ” &&
  “ ((0 : Int) <= ((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4))) ” &&
  “ (((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) = (((2 * (i + 1)) * ((w + h) - 2)) - ((8 * (i + 1)) * ((i + 1) - 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  (((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) <= 10000)

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ((0 : Int) <= ((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)))

noncomputable def solver_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  (((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) = (((2 * (i + 1)) * ((w + h) - 2)) - ((8 * (i + 1)) * ((i + 1) - 1))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib.Spec  w h k total) ”
  &&  emp
) ∨
(
forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib.Spec  w h k (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (w : Int) (h : Int) (k : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Int.mul (4) (k)) <= (((min (α := Int)) (w) (h)) + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 10000)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib.Spec  w h k (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_goal
