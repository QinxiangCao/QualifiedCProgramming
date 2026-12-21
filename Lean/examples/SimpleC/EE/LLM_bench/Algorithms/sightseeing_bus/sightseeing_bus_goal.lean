import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program
open SightseeingBus
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sightseeing_bus_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solve_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Int) (dist)) = (n - 1))) (PreH8 : (((@Zlength Int) (times)) = m)) (PreH9 : (((@Zlength Int) (origins)) = m)) (PreH10 : (((@Zlength Int) (destinations)) = m)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "arr" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "late" ) ) 1000)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) i latest_prefix)
  ** (intArray.undef_seg ( &( "late" ) ) i n)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) i n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (intArray.seg ( &( "late" ) ) (0 : Int) (i + 1) (latest_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "late" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) i n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (intArray.seg ( &( "off" ) ) (0 : Int) (i + 1) (counts_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "off" ) ) (i + 1) n)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) (i + 1) (latest_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "late" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (intArray.seg ( &( "off" ) ) (0 : Int) (i + 1) (counts_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "off" ) ) (i + 1) n)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) (i + 1) (latest_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "late" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) i latest_prefix)
  ** (intArray.undef_seg ( &( "late" ) ) i n)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) i n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i origins (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i origins (0 : Int)) - 1)) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i origins (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i origins (0 : Int)) - 1)) ”
)

noncomputable def solve_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i origins (0 : Int)) - 1) <= INT_MAX) ”

noncomputable def solve_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= ((Znth i origins (0 : Int)) - 1)) ”

noncomputable def solve_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full b m destinations)
  ** ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i destinations (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i destinations (0 : Int)) - 1)) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full b m destinations)
  ** ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i destinations (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i destinations (0 : Int)) - 1)) ”
)

noncomputable def solve_safety_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full b m destinations)
  ** ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i destinations (0 : Int)) - 1) <= INT_MAX) ”

noncomputable def solve_safety_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full b m destinations)
  ** ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= ((Znth i destinations (0 : Int)) - 1)) ”

noncomputable def solve_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full b m destinations)
  ** ((( &( "y" ) )) # Int |->_)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) ”
)

noncomputable def solve_safety_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solve_safety_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) ”

noncomputable def solve_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) ”
)

noncomputable def solve_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solve_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) ”

noncomputable def solve_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** ((( &( "x" ) )) # Int |-> ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (cur >= (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Int) (dist)) = (n - 1))) (PreH13 : (((@Zlength Int) (times)) = m)) (PreH14 : (((@Zlength Int) (origins)) = m)) (PreH15 : (((@Zlength Int) (destinations)) = m)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH22 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH23 : ((0 : Int) <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (cur < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Int) (dist)) = (n - 1))) (PreH13 : (((@Zlength Int) (times)) = m)) (PreH14 : (((@Zlength Int) (origins)) = m)) (PreH15 : (((@Zlength Int) (destinations)) = m)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH22 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH23 : ((0 : Int) <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (cur < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Int) (dist)) = (n - 1))) (PreH13 : (((@Zlength Int) (times)) = m)) (PreH14 : (((@Zlength Int) (origins)) = m)) (PreH15 : (((@Zlength Int) (destinations)) = m)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH22 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH23 : ((0 : Int) <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (cur >= (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Int) (dist)) = (n - 1))) (PreH13 : (((@Zlength Int) (times)) = m)) (PreH14 : (((@Zlength Int) (origins)) = m)) (PreH15 : (((@Zlength Int) (destinations)) = m)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH22 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH23 : ((0 : Int) <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))) ”
)

noncomputable def solve_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))) <= INT_MAX) ”

noncomputable def solve_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))) ”

noncomputable def solve_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((cur + (Znth i dist (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + (Znth i dist (0 : Int)))) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((cur + (Znth i dist (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + (Znth i dist (0 : Int)))) ”
)

noncomputable def solve_safety_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((cur + (Znth i dist (0 : Int))) <= INT_MAX) ”

noncomputable def solve_safety_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= (cur + (Znth i dist (0 : Int)))) ”

noncomputable def solve_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> ((cur + (Znth i dist (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> ((cur + (Znth i dist (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : ((0 : Int) <= k_2)) (PreH2 : (k_2 <= k)) (PreH3 : (k <= 100000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (latest)) = n)) (PreH21 : (((@Zlength Int) (counts)) = n)) (PreH22 : (((@Zlength Int) (arrivals)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solve_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "pos" ) )) # Int |-> ((-1)))
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((0 : Int) < k_2)) (PreH2 : (k_2 <= k)) (PreH3 : (k <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= best)) (PreH7 : (best <= m)) (PreH8 : ((-1) <= pos)) (PreH9 : (pos < i)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Int) (dist)) = (n - 1))) (PreH15 : (((@Zlength Int) (times)) = m)) (PreH16 : (((@Zlength Int) (origins)) = m)) (PreH17 : (((@Zlength Int) (destinations)) = m)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH24 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH25 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH26 : (((@Zlength Int) (latest)) = n)) (PreH27 : (((@Zlength Int) (counts)) = n)) (PreH28 : (((@Zlength Int) (arrivals)) = n)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH37 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH38 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((0 : Int) < k_2)) (PreH2 : (k_2 <= k)) (PreH3 : (k <= 100000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : ((0 : Int) <= best)) (PreH7 : (best <= m)) (PreH8 : ((-1) <= pos)) (PreH9 : (pos < i)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Int) (dist)) = (n - 1))) (PreH15 : (((@Zlength Int) (times)) = m)) (PreH16 : (((@Zlength Int) (origins)) = m)) (PreH17 : (((@Zlength Int) (destinations)) = m)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH24 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH25 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH26 : (((@Zlength Int) (latest)) = n)) (PreH27 : (((@Zlength Int) (counts)) = n)) (PreH28 : (((@Zlength Int) (arrivals)) = n)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH37 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH38 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= best)) (PreH8 : (best <= m)) (PreH9 : ((-1) <= pos)) (PreH10 : (pos < i)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (latest)) = n)) (PreH28 : (((@Zlength Int) (counts)) = n)) (PreH29 : (((@Zlength Int) (arrivals)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH38 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH39 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) > (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) > (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** ((( &( "cnt" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) > (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** ((( &( "cnt" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "off" ) ) n counts)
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((cnt + (Znth j counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + (Znth j counts (0 : Int)))) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "off" ) ) n counts)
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((cnt + (Znth j counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + (Znth j counts (0 : Int)))) ”
)

noncomputable def solve_safety_wit_46_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "off" ) ) n counts)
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((cnt + (Znth j counts (0 : Int))) <= INT_MAX) ”

noncomputable def solve_safety_wit_46_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "off" ) ) n counts)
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= (cnt + (Znth j counts (0 : Int)))) ”

noncomputable def solve_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) > (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + (Znth j counts (0 : Int)))))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solve_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) > (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + (Znth j counts (0 : Int)))))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "best" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "best" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) <= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) <= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= best)) (PreH8 : (best <= m)) (PreH9 : ((-1) <= pos)) (PreH10 : (pos < i)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (latest)) = n)) (PreH28 : (((@Zlength Int) (counts)) = n)) (PreH29 : (((@Zlength Int) (arrivals)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH38 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH39 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (pos >= (0 : Int))) (PreH2 : ((i + 1) >= n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth pos current_dist (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth pos current_dist (0 : Int)) - 1)) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth pos current_dist (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth pos current_dist (0 : Int)) - 1)) ”
)

noncomputable def solve_safety_wit_57_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth pos current_dist (0 : Int)) - 1) <= INT_MAX) ”

noncomputable def solve_safety_wit_57_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= ((Znth pos current_dist (0 : Int)) - 1)) ”

noncomputable def solve_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) ((@replace_Znth Int) (pos) (((Znth pos current_dist (0 : Int)) - 1)) (current_dist)))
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def solve_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) ((@replace_Znth Int) (pos) (((Znth pos current_dist (0 : Int)) - 1)) (current_dist)))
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
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "arr" ) ) n new_arrivals)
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i new_arrivals (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i new_arrivals (0 : Int)) - 1)) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "arr" ) ) n new_arrivals)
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i new_arrivals (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i new_arrivals (0 : Int)) - 1)) ”
)

noncomputable def solve_safety_wit_61_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "arr" ) ) n new_arrivals)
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i new_arrivals (0 : Int)) - 1) <= INT_MAX) ”

noncomputable def solve_safety_wit_61_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "arr" ) ) n new_arrivals)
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= ((Znth i new_arrivals (0 : Int)) - 1)) ”

noncomputable def solve_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "arr" ) ) n new_arrivals)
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) >= (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) >= (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n new_arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((k_2 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k_2 - 1)) ”

noncomputable def solve_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n new_arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((k_2 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k_2 - 1)) ”

noncomputable def solve_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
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
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |->_)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((i + 1) >= n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best = (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((i + 1) >= n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best = (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))) ”
)

noncomputable def solve_safety_wit_75_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= INT_MAX) ”

noncomputable def solve_safety_wit_75_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))) ”

noncomputable def solve_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int)))) ”
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int)))) ”
)

noncomputable def solve_safety_wit_76_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) <= INT_MAX) ”

noncomputable def solve_safety_wit_76_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((INT_MIN) <= (ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int)))) ”

noncomputable def solve_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (((Znth i destinations (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i destinations (0 : Int)) - 1)) ”

noncomputable def solve_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full b m destinations)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "ans" ) )) # Int |-> (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "ans" ) )) # Int |-> (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "pos" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |->_)
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Int) (dist)) = (n - 1))) (PreH8 : (((@Zlength Int) (times)) = m)) (PreH9 : (((@Zlength Int) (origins)) = m)) (PreH10 : (((@Zlength Int) (destinations)) = m)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) ,
  (intArray.undef_full ( &( "arr" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "late" ) ) 1000)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) (0 : Int) latest_prefix)
  ** (intArray.undef_seg ( &( "late" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) (0 : Int) counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Int) (dist)) = (n - 1))) (PreH8 : (((@Zlength Int) (times)) = m)) (PreH9 : (((@Zlength Int) (origins)) = m)) (PreH10 : (((@Zlength Int) (destinations)) = m)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) ,
  (intArray.undef_full ( &( "arr" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "late" ) ) 1000)
|--
  “ (WorkspacesZeroPrefix (@List.nil Int) (@List.nil Int) (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (intArray.undef_seg ( &( "late" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
)

noncomputable def solve_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Int) (dist)) = (n - 1))) (PreH8 : (((@Zlength Int) (times)) = m)) (PreH9 : (((@Zlength Int) (origins)) = m)) (PreH10 : (((@Zlength Int) (destinations)) = m)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) ,
  (intArray.undef_full ( &( "arr" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "late" ) ) 1000)
|--
  “ (WorkspacesZeroPrefix (@List.nil Int) (@List.nil Int) (0 : Int)) ”

noncomputable def solve_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Int) (dist)) = (n - 1))) (PreH8 : (((@Zlength Int) (times)) = m)) (PreH9 : (((@Zlength Int) (origins)) = m)) (PreH10 : (((@Zlength Int) (destinations)) = m)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) ,
  (intArray.undef_full ( &( "arr" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "late" ) ) 1000)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def solve_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Int) (dist)) = (n - 1))) (PreH8 : (((@Zlength Int) (times)) = m)) (PreH9 : (((@Zlength Int) (origins)) = m)) (PreH10 : (((@Zlength Int) (destinations)) = m)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) ,
  (intArray.undef_full ( &( "arr" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "late" ) ) 1000)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def solve_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 100000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 10000)) (PreH7 : (((@Zlength Int) (dist)) = (n - 1))) (PreH8 : (((@Zlength Int) (times)) = m)) (PreH9 : (((@Zlength Int) (origins)) = m)) (PreH10 : (((@Zlength Int) (destinations)) = m)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) ,
  (intArray.undef_full ( &( "arr" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "late" ) ) 1000)
|--
  (intArray.undef_seg ( &( "late" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (intArray.seg ( &( "off" ) ) (0 : Int) (i + 1) (counts_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "off" ) ) (i + 1) n)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) (i + 1) (latest_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "late" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) (i + 1) latest_prefix_2)
  ** (intArray.undef_seg ( &( "late" ) ) (i + 1) n)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) (i + 1) counts_prefix_2)
  ** (intArray.undef_seg ( &( "off" ) ) (i + 1) n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  TT && emp 
|--
  “ (WorkspacesZeroPrefix (latest_prefix ++ ((0 : Int) :: (@List.nil Int))) (counts_prefix ++ ((0 : Int) :: (@List.nil Int))) (i + 1)) ” &&
  “ (((@Zlength Int) ((counts_prefix ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1)) ” &&
  “ (((@Zlength Int) ((latest_prefix ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (WorkspacesZeroPrefix (latest_prefix ++ ((0 : Int) :: (@List.nil Int))) (counts_prefix ++ ((0 : Int) :: (@List.nil Int))) (i + 1))

noncomputable def solve_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (((@Zlength Int) ((counts_prefix ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1))

noncomputable def solve_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (((@Zlength Int) ((latest_prefix ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1))

noncomputable def solve_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) i latest_prefix)
  ** (intArray.undef_seg ( &( "late" ) ) i n)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) i n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  TT && emp 
|--
  “ (PassengerAggregationPrefix n m times origins destinations (0 : Int) latest_prefix counts_prefix) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) counts_prefix) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_prefix) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_prefix) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_prefix) ”
  &&  emp
)

noncomputable def solve_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (PassengerAggregationPrefix n m times origins destinations (0 : Int) latest_prefix counts_prefix)

noncomputable def solve_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) counts_prefix)

noncomputable def solve_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_prefix)

noncomputable def solve_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest_prefix)

noncomputable def solve_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest_prefix)

noncomputable def solve_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full b m destinations)
  ** ((( &( "y" ) )) # Int |-> (((Znth i destinations (0 : Int)) - 1)))
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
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
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins (0 : Int)) - 1) <= INT_MAX)) (PreH6 : (((Znth i destinations (0 : Int)) - 1) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins (0 : Int)) - 1) >= INT_MIN)) (PreH12 : (((Znth i destinations (0 : Int)) - 1) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : ((0 : Int) <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  TT && emp 
|--
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins (0 : Int)) - 1) <= INT_MAX)) (PreH6 : (((Znth i destinations (0 : Int)) - 1) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins (0 : Int)) - 1) >= INT_MIN)) (PreH12 : (((Znth i destinations (0 : Int)) - 1) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : ((0 : Int) <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)

noncomputable def solve_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins (0 : Int)) - 1) <= INT_MAX)) (PreH6 : (((Znth i destinations (0 : Int)) - 1) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins (0 : Int)) - 1) >= INT_MIN)) (PreH12 : (((Znth i destinations (0 : Int)) - 1) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : ((0 : Int) <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))

noncomputable def solve_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins (0 : Int)) - 1) <= INT_MAX)) (PreH6 : (((Znth i destinations (0 : Int)) - 1) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins (0 : Int)) - 1) >= INT_MIN)) (PreH12 : (((Znth i destinations (0 : Int)) - 1) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : ((0 : Int) <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)

noncomputable def solve_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i origins (0 : Int)) - 1) <= INT_MAX)) (PreH6 : (((Znth i destinations (0 : Int)) - 1) <= INT_MAX)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((Znth i origins (0 : Int)) - 1) >= INT_MIN)) (PreH12 : (((Znth i destinations (0 : Int)) - 1) >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : ((0 : Int) <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))

noncomputable def solve_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  TT && emp 
|--
  “ (PassengerAggregationPrefix n m times origins destinations (i + 1) ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))) = n) ”
  &&  emp
)

noncomputable def solve_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (PassengerAggregationPrefix n m times origins destinations (i + 1) ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))

noncomputable def solve_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))

noncomputable def solve_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))

noncomputable def solve_entail_wit_5_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (100000)) ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))

noncomputable def solve_entail_wit_5_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))

noncomputable def solve_entail_wit_5_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))) = n)

noncomputable def solve_entail_wit_5_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))) = n)

noncomputable def solve_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  TT && emp 
|--
  “ (PassengerAggregationPrefix n m times origins destinations (i + 1) latest ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))) = n) ”
  &&  emp
)

noncomputable def solve_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (PassengerAggregationPrefix n m times origins destinations (i + 1) latest ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))

noncomputable def solve_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))

noncomputable def solve_entail_wit_5_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))

noncomputable def solve_entail_wit_5_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) (((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int)) + 1)) (counts)))) = n)

noncomputable def solve_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (0 : Int) arrivals_prefix)
  ** (intArray.undef_seg ( &( "arr" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest (@List.nil Int) (0 : Int) (0 : Int)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ (StationSummaryState n m times origins destinations latest counts) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solve_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (ArrivalSimulationPrefix n dist latest (@List.nil Int) (0 : Int) (0 : Int))

noncomputable def solve_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)

noncomputable def solve_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (StationSummaryState n m times origins destinations latest counts)

noncomputable def solve_entail_wit_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solve_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) arrivals_prefix_2)
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest (arrivals_prefix ++ (cur :: (@List.nil Int))) (i + 1) ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))) ” &&
  “ (((@Zlength Int) ((arrivals_prefix ++ (cur :: (@List.nil Int))))) = (i + 1)) ” &&
  “ (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))) <= 200000) ” &&
  “ ((0 : Int) <= ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int)))) ”
  &&  emp
)

noncomputable def solve_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (ArrivalSimulationPrefix n dist latest (arrivals_prefix ++ (cur :: (@List.nil Int))) (i + 1) ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))))

noncomputable def solve_entail_wit_7_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (((@Zlength Int) ((arrivals_prefix ++ (cur :: (@List.nil Int))))) = (i + 1))

noncomputable def solve_entail_wit_7_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))) <= 200000)

noncomputable def solve_entail_wit_7_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  ((0 : Int) <= ((Znth i latest (0 : Int)) + (Znth i dist (0 : Int))))

noncomputable def solve_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) arrivals_prefix_2)
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest (arrivals_prefix ++ (cur :: (@List.nil Int))) (i + 1) (cur + (Znth i dist (0 : Int)))) ” &&
  “ (((@Zlength Int) ((arrivals_prefix ++ (cur :: (@List.nil Int))))) = (i + 1)) ” &&
  “ ((cur + (Znth i dist (0 : Int))) <= 200000) ” &&
  “ ((0 : Int) <= (cur + (Znth i dist (0 : Int)))) ”
  &&  emp
)

noncomputable def solve_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (ArrivalSimulationPrefix n dist latest (arrivals_prefix ++ (cur :: (@List.nil Int))) (i + 1) (cur + (Znth i dist (0 : Int))))

noncomputable def solve_entail_wit_7_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (((@Zlength Int) ((arrivals_prefix ++ (cur :: (@List.nil Int))))) = (i + 1))

noncomputable def solve_entail_wit_7_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  ((cur + (Znth i dist (0 : Int))) <= 200000)

noncomputable def solve_entail_wit_7_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  ((0 : Int) <= (cur + (Znth i dist (0 : Int))))

noncomputable def solve_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) arrivals_prefix_2)
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest (arrivals_prefix ++ (cur :: (@List.nil Int))) (i + 1) (Znth i latest (0 : Int))) ” &&
  “ (((@Zlength Int) ((arrivals_prefix ++ (cur :: (@List.nil Int))))) = (i + 1)) ” &&
  “ ((Znth i latest (0 : Int)) <= 200000) ”
  &&  emp
)

noncomputable def solve_entail_wit_7_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (ArrivalSimulationPrefix n dist latest (arrivals_prefix ++ (cur :: (@List.nil Int))) (i + 1) (Znth i latest (0 : Int)))

noncomputable def solve_entail_wit_7_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (((@Zlength Int) ((arrivals_prefix ++ (cur :: (@List.nil Int))))) = (i + 1))

noncomputable def solve_entail_wit_7_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  ((Znth i latest (0 : Int)) <= 200000)

noncomputable def solve_entail_wit_7_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) arrivals_prefix_2)
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  TT && emp 
|--
  “ (ArrivalSimulationPrefix n dist latest (arrivals_prefix ++ (cur :: (@List.nil Int))) (i + 1) cur) ” &&
  “ (((@Zlength Int) ((arrivals_prefix ++ (cur :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_7_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (ArrivalSimulationPrefix n dist latest (arrivals_prefix ++ (cur :: (@List.nil Int))) (i + 1) cur)

noncomputable def solve_entail_wit_7_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (((@Zlength Int) ((arrivals_prefix ++ (cur :: (@List.nil Int))))) = (i + 1))

noncomputable def solve_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) i arrivals_prefix)
  ** (intArray.undef_seg ( &( "arr" ) ) i n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  TT && emp 
|--
  “ (BoosterProgress n m k k dist times origins destinations dist latest counts arrivals_prefix) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_prefix) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_prefix) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (latest)) = n) ”
  &&  emp
)

noncomputable def solve_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (BoosterProgress n m k k dist times origins destinations dist latest counts arrivals_prefix)

noncomputable def solve_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals_prefix)

noncomputable def solve_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals_prefix)

noncomputable def solve_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (((@Zlength Int) (counts)) = n)

noncomputable def solve_entail_wit_8_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (((@Zlength Int) (latest)) = n)

noncomputable def solve_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) current_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  TT && emp 
|--
  “ (EdgeChoicePrefix n current_dist counts latest arrivals (0 : Int) (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  (EdgeChoicePrefix n current_dist counts latest arrivals (0 : Int) (0 : Int) (-1))

noncomputable def solve_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) > (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) current_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) > (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  TT && emp 
|--
  “ (MarginalBenefitScan counts latest arrivals i (i + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solve_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) > (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (MarginalBenefitScan counts latest arrivals i (i + 1) (0 : Int))

noncomputable def solve_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) > (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) current_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) > (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  TT && emp 
|--
  “ (MarginalBenefitScan counts latest arrivals i (j + 1) (cnt + (Znth j counts (0 : Int)))) ” &&
  “ ((cnt + (Znth j counts (0 : Int))) <= m) ” &&
  “ ((0 : Int) <= (cnt + (Znth j counts (0 : Int)))) ”
  &&  emp
)

noncomputable def solve_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) > (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (MarginalBenefitScan counts latest arrivals i (j + 1) (cnt + (Znth j counts (0 : Int))))

noncomputable def solve_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) > (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  ((cnt + (Znth j counts (0 : Int))) <= m)

noncomputable def solve_entail_wit_11_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) > (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  ((0 : Int) <= (cnt + (Znth j counts (0 : Int))))

noncomputable def solve_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) current_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  TT && emp 
|--
  “ (EdgeMarginalBenefit n counts latest arrivals i cnt) ”
  &&  emp
)

noncomputable def solve_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (EdgeMarginalBenefit n counts latest arrivals i cnt)

noncomputable def solve_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) <= (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) current_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) <= (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  TT && emp 
|--
  “ (EdgeMarginalBenefit n counts latest arrivals i (cnt + (Znth j counts (0 : Int)))) ” &&
  “ ((cnt + (Znth j counts (0 : Int))) <= m) ” &&
  “ ((0 : Int) <= (cnt + (Znth j counts (0 : Int)))) ”
  &&  emp
)

noncomputable def solve_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) <= (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (EdgeMarginalBenefit n counts latest arrivals i (cnt + (Znth j counts (0 : Int))))

noncomputable def solve_entail_wit_12_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) <= (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  ((cnt + (Znth j counts (0 : Int))) <= m)

noncomputable def solve_entail_wit_12_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth j arrivals (0 : Int)) <= (Znth j latest (0 : Int)))) (PreH2 : (j < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < (n - 1))) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= m)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= m)) (PreH14 : ((-1) <= pos)) (PreH15 : (pos < i)) (PreH16 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (1 <= m)) (PreH20 : (m <= 10000)) (PreH21 : (((@Zlength Int) (dist)) = (n - 1))) (PreH22 : (((@Zlength Int) (times)) = m)) (PreH23 : (((@Zlength Int) (origins)) = m)) (PreH24 : (((@Zlength Int) (destinations)) = m)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH31 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH32 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : (((@Zlength Int) (arrivals)) = n)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH44 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH45 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH46 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  ((0 : Int) <= (cnt + (Znth j counts (0 : Int))))

noncomputable def solve_entail_wit_13_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full d (n - 1) current_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  TT && emp 
|--
  “ (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1) cnt i) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (current_dist)) = (n - 1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_13_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1) cnt i)

noncomputable def solve_entail_wit_13_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)

noncomputable def solve_entail_wit_13_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)

noncomputable def solve_entail_wit_13_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)

noncomputable def solve_entail_wit_13_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)

noncomputable def solve_entail_wit_13_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)

noncomputable def solve_entail_wit_13_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)

noncomputable def solve_entail_wit_13_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)

noncomputable def solve_entail_wit_13_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)

noncomputable def solve_entail_wit_13_1_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (((@Zlength Int) (arrivals)) = n)

noncomputable def solve_entail_wit_13_1_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (((@Zlength Int) (counts)) = n)

noncomputable def solve_entail_wit_13_1_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (((@Zlength Int) (latest)) = n)

noncomputable def solve_entail_wit_13_1_split_goal_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best < cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (((@Zlength Int) (current_dist)) = (n - 1))

noncomputable def solve_entail_wit_13_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full d (n - 1) current_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  TT && emp 
|--
  “ (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1) best pos) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (current_dist)) = (n - 1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_13_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1) best pos)

noncomputable def solve_entail_wit_13_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)

noncomputable def solve_entail_wit_13_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)

noncomputable def solve_entail_wit_13_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)

noncomputable def solve_entail_wit_13_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)

noncomputable def solve_entail_wit_13_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)

noncomputable def solve_entail_wit_13_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)

noncomputable def solve_entail_wit_13_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)

noncomputable def solve_entail_wit_13_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)

noncomputable def solve_entail_wit_13_2_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (((@Zlength Int) (arrivals)) = n)

noncomputable def solve_entail_wit_13_2_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (((@Zlength Int) (counts)) = n)

noncomputable def solve_entail_wit_13_2_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (((@Zlength Int) (latest)) = n)

noncomputable def solve_entail_wit_13_2_split_goal_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (cnt : Int) (best : Int) (pos : Int) (j : Int) ,
forall (PreH1 : (best >= cnt)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= m)) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : ((i + 1) <= j)) (PreH14 : (j <= n)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH32 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH33 : (EdgeMarginalBenefit n counts latest arrivals i cnt)) ,
  (((@Zlength Int) (current_dist)) = (n - 1))

noncomputable def solve_entail_wit_13_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) <= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) current_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) <= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  TT && emp 
|--
  “ (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1) best pos) ”
  &&  emp
)

noncomputable def solve_entail_wit_13_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((Znth i current_dist (0 : Int)) <= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (EdgeChoicePrefix n current_dist counts latest arrivals (i + 1) best pos)

noncomputable def solve_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) ((@replace_Znth Int) (pos) (((Znth pos current_dist (0 : Int)) - 1)) (current_dist)))
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n new_arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  TT && emp 
|--
  EX old_dist : (List Int),
  “ ((0 : Int) <= pos) ” &&
  “ (pos < (((@Zlength Int) (latest)) - 1)) ” &&
  “ ((0 : Int) < best) ” &&
  “ ((pos + 1) <= (pos + 1)) ” &&
  “ ((pos + 1) <= ((@Zlength Int) (latest))) ” &&
  “ (((@Zlength Int) (old_dist)) = (((@Zlength Int) (latest)) - 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (pos) (((Znth pos current_dist (0 : Int)) - 1)) (current_dist)))) = (((@Zlength Int) (latest)) - 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (pos) (((Znth pos current_dist (0 : Int)) - 1)) (current_dist))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) ((@replace_Znth Int) (pos) (((Znth pos current_dist (0 : Int)) - 1)) (current_dist))) ” &&
  “ (BoosterProgress ((@Zlength Int) (latest)) ((@Zlength Int) (times)) k k_2 dist times origins destinations old_dist latest counts latest) ” &&
  “ (BestBoostChoice ((@Zlength Int) (latest)) old_dist counts latest latest best pos) ” &&
  “ (ArrivalRepairProgress ((@Zlength Int) (latest)) old_dist latest ((@replace_Znth Int) (pos) (((Znth pos current_dist (0 : Int)) - 1)) (current_dist)) arrivals latest pos (pos + 1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) >= (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) new_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n new_arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) >= (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  TT && emp 
|--
  EX old_dist_2 : (List Int),
  “ ((pos + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (old_arrivals))) ” &&
  “ (((@Zlength Int) (old_dist_2)) = (((@Zlength Int) (old_arrivals)) - 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))) = ((@Zlength Int) (old_arrivals))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals))) ” &&
  “ (BoosterProgress ((@Zlength Int) (old_arrivals)) ((@Zlength Int) (times)) k k_2 dist times origins destinations old_dist_2 latest counts old_arrivals) ” &&
  “ (BestBoostChoice ((@Zlength Int) (old_arrivals)) old_dist_2 counts latest old_arrivals best pos) ” &&
  “ (ArrivalRepairProgress ((@Zlength Int) (old_arrivals)) old_dist_2 old_arrivals new_dist ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) latest pos (i + 1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_16_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n new_arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  TT && emp 
|--
  “ (BoosterProgress n m k (k_2 - 1) dist times origins destinations new_dist latest counts new_arrivals) ”
  &&  emp
)

noncomputable def solve_entail_wit_16_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (BoosterProgress n m k (k_2 - 1) dist times origins destinations new_dist latest counts new_arrivals)

noncomputable def solve_entail_wit_16_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  TT && emp 
|--
  “ (BoosterProgress n m k (k_2 - 1) dist times origins destinations new_dist latest counts ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))) = n) ”
  &&  emp
)

noncomputable def solve_entail_wit_16_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (BoosterProgress n m k (k_2 - 1) dist times origins destinations new_dist latest counts ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))

noncomputable def solve_entail_wit_16_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (200000)) ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))

noncomputable def solve_entail_wit_16_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))

noncomputable def solve_entail_wit_16_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int)) < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < (n - 1))) (PreH8 : ((0 : Int) < best)) (PreH9 : (best <= m)) (PreH10 : ((pos + 1) <= i)) (PreH11 : (i <= n)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (old_arrivals)) = n)) (PreH30 : (((@Zlength Int) (new_arrivals)) = n)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH41 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH42 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH43 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (((@Zlength Int) (((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))) = n)

noncomputable def solve_entail_wit_17_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  TT && emp 
|--
  “ (TravelSumPrefix m times destinations arrivals (0 : Int) (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) destinations) ” &&
  “ (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals) ”
  &&  emp
)

noncomputable def solve_entail_wit_17_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  (TravelSumPrefix m times destinations arrivals (0 : Int) (0 : Int))

noncomputable def solve_entail_wit_17_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)

noncomputable def solve_entail_wit_17_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10000)) (PreH9 : (((@Zlength Int) (dist)) = (n - 1))) (PreH10 : (((@Zlength Int) (times)) = m)) (PreH11 : (((@Zlength Int) (origins)) = m)) (PreH12 : (((@Zlength Int) (destinations)) = m)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH19 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH20 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : (((@Zlength Int) (arrivals)) = n)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH32 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) ,
  (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals)

noncomputable def solve_entail_wit_17_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((i + 1) >= n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((i + 1) >= n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  TT && emp 
|--
  “ (TravelSumPrefix m times destinations arrivals (0 : Int) (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) destinations) ” &&
  “ (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals) ”
  &&  emp
)

noncomputable def solve_entail_wit_17_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((i + 1) >= n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (TravelSumPrefix m times destinations arrivals (0 : Int) (0 : Int))

noncomputable def solve_entail_wit_17_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((i + 1) >= n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)

noncomputable def solve_entail_wit_17_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (pos < (0 : Int))) (PreH2 : ((i + 1) >= n)) (PreH3 : ((0 : Int) < k_2)) (PreH4 : (k_2 <= k)) (PreH5 : (k <= 100000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= m)) (PreH10 : ((-1) <= pos)) (PreH11 : (pos < i)) (PreH12 : (2 <= n)) (PreH13 : (n <= 1000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 10000)) (PreH16 : (((@Zlength Int) (dist)) = (n - 1))) (PreH17 : (((@Zlength Int) (times)) = m)) (PreH18 : (((@Zlength Int) (origins)) = m)) (PreH19 : (((@Zlength Int) (destinations)) = m)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH27 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (latest)) = n)) (PreH29 : (((@Zlength Int) (counts)) = n)) (PreH30 : (((@Zlength Int) (arrivals)) = n)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH40 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals)

noncomputable def solve_entail_wit_17_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best = (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best = (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  TT && emp 
|--
  “ (TravelSumPrefix m times destinations arrivals (0 : Int) (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) destinations) ” &&
  “ (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals) ”
  &&  emp
)

noncomputable def solve_entail_wit_17_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best = (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (TravelSumPrefix m times destinations arrivals (0 : Int) (0 : Int))

noncomputable def solve_entail_wit_17_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best = (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)

noncomputable def solve_entail_wit_17_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best = (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (OptimizedBusState n m k dist times origins destinations current_dist latest counts arrivals)

noncomputable def solve_entail_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : ((0 : Int) <= ans)) (PreH8 : (ans <= (i * 200000))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Int) (dist)) = (n - 1))) (PreH15 : (((@Zlength Int) (times)) = m)) (PreH16 : (((@Zlength Int) (origins)) = m)) (PreH17 : (((@Zlength Int) (destinations)) = m)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH24 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH26 : (((@Zlength Int) (arrivals)) = n)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  ((( &( "n" ) )) # Int |-> (n))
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (k_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  TT && emp 
|--
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ”
  &&  emp
)

noncomputable def solve_entail_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (k_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)

noncomputable def solve_entail_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (k_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))

noncomputable def solve_entail_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (intArray.full d (n - 1) final_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest_2)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts_2)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals_2)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  TT && emp 
|--
  “ (TravelSumPrefix m times destinations arrivals (i + 1) ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))) ” &&
  “ (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= 2000000000) ” &&
  “ (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= ((i + 1) * 200000)) ” &&
  “ ((0 : Int) <= ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int)))) ”
  &&  emp
)

noncomputable def solve_entail_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (TravelSumPrefix m times destinations arrivals (i + 1) ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))))

noncomputable def solve_entail_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= 2000000000)

noncomputable def solve_entail_wit_19_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))) <= ((i + 1) * 200000))

noncomputable def solve_entail_wit_19_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  ((0 : Int) <= ((ans + (Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))) - (Znth i times (0 : Int))))

noncomputable def solve_entail_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : ((0 : Int) <= ans)) (PreH8 : (ans <= (i * 200000))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Int) (dist)) = (n - 1))) (PreH15 : (((@Zlength Int) (times)) = m)) (PreH16 : (((@Zlength Int) (origins)) = m)) (PreH17 : (((@Zlength Int) (destinations)) = m)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH24 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH26 : (((@Zlength Int) (arrivals)) = n)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  EX final_dist_2 : (List Int),
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans) ”
  &&  (intArray.full d (n - 1) final_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_full ( &( "late" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "arr" ) ) 1000)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |->_)
) ∨
(
forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : ((0 : Int) <= ans)) (PreH8 : (ans <= (i * 200000))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Int) (dist)) = (n - 1))) (PreH15 : (((@Zlength Int) (times)) = m)) (PreH16 : (((@Zlength Int) (origins)) = m)) (PreH17 : (((@Zlength Int) (destinations)) = m)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH24 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH26 : (((@Zlength Int) (arrivals)) = n)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans) ”
  &&  (intArray.undef_full ( &( "late" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "arr" ) ) 1000)
)

noncomputable def solve_entail_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : ((0 : Int) <= ans)) (PreH8 : (ans <= (i * 200000))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Int) (dist)) = (n - 1))) (PreH15 : (((@Zlength Int) (times)) = m)) (PreH16 : (((@Zlength Int) (origins)) = m)) (PreH17 : (((@Zlength Int) (destinations)) = m)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH24 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH26 : (((@Zlength Int) (arrivals)) = n)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans) ”

noncomputable def solve_entail_wit_20_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= m)) (PreH7 : ((0 : Int) <= ans)) (PreH8 : (ans <= (i * 200000))) (PreH9 : (ans <= 2000000000)) (PreH10 : (2 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 10000)) (PreH14 : (((@Zlength Int) (dist)) = (n - 1))) (PreH15 : (((@Zlength Int) (times)) = m)) (PreH16 : (((@Zlength Int) (origins)) = m)) (PreH17 : (((@Zlength Int) (destinations)) = m)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH24 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH25 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH26 : (((@Zlength Int) (arrivals)) = n)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH30 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  (intArray.undef_full ( &( "late" ) ) 1000)
  ** (intArray.undef_full ( &( "off" ) ) 1000)
  ** (intArray.undef_full ( &( "arr" ) ) 1000)

noncomputable def solve_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (ans : Int) ,
forall (PreH1 : (SightseeingMinimumTotal n m k dist times origins destinations ans)) ,
  (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
|--
  EX final_dist_2 : (List Int),
  “ (SightseeingMinimumTotal n m k dist times origins destinations ans) ”
  &&  (intArray.full d (n - 1) final_dist_2)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)

noncomputable def solve_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) i latest_prefix)
  ** (intArray.undef_seg ( &( "late" ) ) i n)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) i n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (latest_prefix)) = i) ” &&
  “ (((@Zlength Int) (counts_prefix)) = i) ” &&
  “ (WorkspacesZeroPrefix latest_prefix counts_prefix i) ” &&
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
  &&  (((( &( "late" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "late" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) i latest_prefix)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) i n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest_prefix : (List Int)) (counts_prefix : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (((@Zlength Int) (latest_prefix)) = i)) (PreH5 : (((@Zlength Int) (counts_prefix)) = i)) (PreH6 : (WorkspacesZeroPrefix latest_prefix counts_prefix i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) ,
  (intArray.seg ( &( "late" ) ) (0 : Int) (i + 1) (latest_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "late" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) i n)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (latest_prefix)) = i) ” &&
  “ (((@Zlength Int) (counts_prefix)) = i) ” &&
  “ (WorkspacesZeroPrefix latest_prefix counts_prefix i) ” &&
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
  &&  (((( &( "off" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "off" ) ) (i + 1) n)
  ** (intArray.seg ( &( "late" ) ) (0 : Int) (i + 1) (latest_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "late" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.seg ( &( "off" ) ) (0 : Int) i counts_prefix)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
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
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i origins (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10000)) (PreH8 : (((@Zlength Int) (dist)) = (n - 1))) (PreH9 : (((@Zlength Int) (times)) = m)) (PreH10 : (((@Zlength Int) (origins)) = m)) (PreH11 : (((@Zlength Int) (destinations)) = m)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH18 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH19 : ((0 : Int) <= k)) (PreH20 : (k <= 100000)) (PreH21 : (((@Zlength Int) (latest)) = n)) (PreH22 : (((@Zlength Int) (counts)) = n)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH27 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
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
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i destinations (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) = (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) = (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH7 : (k <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (i < m)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : ((0 : Int) <= k)) (PreH32 : (k <= 100000)) (PreH33 : (((@Zlength Int) (latest)) = n)) (PreH34 : (((@Zlength Int) (counts)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH39 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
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
  &&  (((( &( "late" ) ) + ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) * sizeof(INT)))) # Int |-> ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int))))
  ** (intArray.missing_i ( &( "late" ) ) (((@Znth Int) (i) (origins) ((0 : Int))) - 1) (0 : Int) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH3 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH4 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH5 : (k <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (2 <= n)) (PreH15 : (n <= 1000)) (PreH16 : (1 <= m)) (PreH17 : (m <= 10000)) (PreH18 : (((@Zlength Int) (dist)) = (n - 1))) (PreH19 : (((@Zlength Int) (times)) = m)) (PreH20 : (((@Zlength Int) (origins)) = m)) (PreH21 : (((@Zlength Int) (destinations)) = m)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH28 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= 100000)) (PreH31 : (((@Zlength Int) (latest)) = n)) (PreH32 : (((@Zlength Int) (counts)) = n)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH37 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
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
  &&  (((t + (i * sizeof(INT)))) # Int |-> ((Znth i times (0 : Int))))
  ** (intArray.missing_i t i (0 : Int) m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int))) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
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
  &&  (((t + (i * sizeof(INT)))) # Int |-> ((Znth i times (0 : Int))))
  ** (intArray.missing_i t i (0 : Int) m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int))) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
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
  &&  (((( &( "late" ) ) + ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "late" ) ) (((@Znth Int) (i) (origins) ((0 : Int))) - 1) (0 : Int) n latest)
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int))) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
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
  &&  (((( &( "off" ) ) + ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) * sizeof(INT)))) # Int |-> ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int))))
  ** (intArray.missing_i ( &( "off" ) ) (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) (0 : Int) n counts)
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) < (Znth i times (0 : Int))) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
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
  &&  (((( &( "off" ) ) + ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "off" ) ) (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) (0 : Int) n counts)
  ** (intArray.full ( &( "late" ) ) n ((@replace_Znth Int) ((((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ((Znth i times (0 : Int))) (latest)))
  ** (intArray.full t m times)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int))) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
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
  &&  (((( &( "off" ) ) + ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) * sizeof(INT)))) # Int |-> ((Znth (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) counts (0 : Int))))
  ** (intArray.missing_i ( &( "off" ) ) (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) (0 : Int) n counts)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int)))) (PreH2 : ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1))) (PreH3 : ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n)) (PreH4 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH5 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH6 : (k <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (k >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i < m)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : (2 <= n)) (PreH16 : (n <= 1000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 10000)) (PreH19 : (((@Zlength Int) (dist)) = (n - 1))) (PreH20 : (((@Zlength Int) (times)) = m)) (PreH21 : (((@Zlength Int) (origins)) = m)) (PreH22 : (((@Zlength Int) (destinations)) = m)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH29 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH30 : ((0 : Int) <= k)) (PreH31 : (k <= 100000)) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH38 : (PassengerAggregationPrefix n m times origins destinations i latest counts)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((Znth (((@Znth Int) (i) (origins) ((0 : Int))) - 1) latest (0 : Int)) >= (Znth i times (0 : Int))) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (origins) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (origins) ((0 : Int))) - 1) < n) ” &&
  “ ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1)) ” &&
  “ ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n) ” &&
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
  &&  (((( &( "off" ) ) + ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "off" ) ) (((@Znth Int) (i) (destinations) ((0 : Int))) - 1) (0 : Int) n counts)
  ** (intArray.full t m times)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.full b m destinations)
  ** (intArray.full a m origins)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_full ( &( "arr" ) ) n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) i arrivals_prefix)
  ** (intArray.undef_seg ( &( "arr" ) ) i n)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix)) = i) ” &&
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
  “ (StationSummaryState n m times origins destinations latest counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur) ”
  &&  (((( &( "arr" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) i arrivals_prefix)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= cur)) (PreH5 : (cur <= 200000)) (PreH6 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 10000)) (PreH11 : (((@Zlength Int) (dist)) = (n - 1))) (PreH12 : (((@Zlength Int) (times)) = m)) (PreH13 : (((@Zlength Int) (origins)) = m)) (PreH14 : (((@Zlength Int) (destinations)) = m)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH21 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k <= 100000)) (PreH24 : (StationSummaryState n m times origins destinations latest counts)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH29 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix)) = i) ” &&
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
  “ (StationSummaryState n m times origins destinations latest counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur) ”
  &&  (((( &( "late" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i latest (0 : Int))))
  ** (intArray.missing_i ( &( "late" ) ) i (0 : Int) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : (cur < (Znth i latest (0 : Int)))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= cur)) (PreH6 : (cur <= 200000)) (PreH7 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 10000)) (PreH12 : (((@Zlength Int) (dist)) = (n - 1))) (PreH13 : (((@Zlength Int) (times)) = m)) (PreH14 : (((@Zlength Int) (origins)) = m)) (PreH15 : (((@Zlength Int) (destinations)) = m)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH22 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH23 : ((0 : Int) <= k)) (PreH24 : (k <= 100000)) (PreH25 : (StationSummaryState n m times origins destinations latest counts)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH30 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (cur < (Znth i latest (0 : Int))) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix)) = i) ” &&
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
  “ (StationSummaryState n m times origins destinations latest counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur) ”
  &&  (((( &( "late" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i latest (0 : Int))))
  ** (intArray.missing_i ( &( "late" ) ) i (0 : Int) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur < (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) < n) ” &&
  “ (cur < (Znth i latest (0 : Int))) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix)) = i) ” &&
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
  “ (StationSummaryState n m times origins destinations latest counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur) ”
  &&  (((d + (i * sizeof(INT)))) # Int |-> ((Znth i dist (0 : Int))))
  ** (intArray.missing_i d i (0 : Int) (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (latest : (List Int)) (counts : (List Int)) (arrivals_prefix : (List Int)) (i : Int) (cur : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (cur >= (Znth i latest (0 : Int)))) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= cur)) (PreH7 : (cur <= 200000)) (PreH8 : (((@Zlength Int) (arrivals_prefix)) = i)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 10000)) (PreH13 : (((@Zlength Int) (dist)) = (n - 1))) (PreH14 : (((@Zlength Int) (times)) = m)) (PreH15 : (((@Zlength Int) (origins)) = m)) (PreH16 : (((@Zlength Int) (destinations)) = m)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH23 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH24 : ((0 : Int) <= k)) (PreH25 : (k <= 100000)) (PreH26 : (StationSummaryState n m times origins destinations latest counts)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH31 : (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur)) ,
  (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full d (n - 1) dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) < n) ” &&
  “ (cur >= (Znth i latest (0 : Int))) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur <= 200000) ” &&
  “ (((@Zlength Int) (arrivals_prefix)) = i) ” &&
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
  “ (StationSummaryState n m times origins destinations latest counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ (ArrivalSimulationPrefix n dist latest arrivals_prefix i cur) ”
  &&  (((d + (i * sizeof(INT)))) # Int |-> ((Znth i dist (0 : Int))))
  ** (intArray.missing_i d i (0 : Int) (n - 1) dist)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.seg ( &( "arr" ) ) (0 : Int) (i + 1) (arrivals_prefix ++ (cur :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "arr" ) ) (i + 1) n)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n - 1))) (PreH7 : ((0 : Int) <= best)) (PreH8 : (best <= m)) (PreH9 : ((-1) <= pos)) (PreH10 : (pos < i)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (latest)) = n)) (PreH28 : (((@Zlength Int) (counts)) = n)) (PreH29 : (((@Zlength Int) (arrivals)) = n)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH38 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH39 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals) ” &&
  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos) ”
  &&  (((d + (i * sizeof(INT)))) # Int |-> ((Znth i current_dist (0 : Int))))
  ** (intArray.missing_i d i (0 : Int) (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (j < n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= m) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
  “ ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int)))) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals) ” &&
  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos) ” &&
  “ (MarginalBenefitScan counts latest arrivals i j cnt) ”
  &&  (((( &( "off" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j counts (0 : Int))))
  ** (intArray.missing_i ( &( "off" ) ) j (0 : Int) n counts)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (j < n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= m) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
  “ ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int)))) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals) ” &&
  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos) ” &&
  “ (MarginalBenefitScan counts latest arrivals i j cnt) ”
  &&  (((( &( "arr" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j arrivals (0 : Int))))
  ** (intArray.missing_i ( &( "arr" ) ) j (0 : Int) n arrivals)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (j : Int) (cnt : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < (n - 1))) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= m)) (PreH11 : ((0 : Int) <= best)) (PreH12 : (best <= m)) (PreH13 : ((-1) <= pos)) (PreH14 : (pos < i)) (PreH15 : ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int))))) (PreH16 : (2 <= n)) (PreH17 : (n <= 1000)) (PreH18 : (1 <= m)) (PreH19 : (m <= 10000)) (PreH20 : (((@Zlength Int) (dist)) = (n - 1))) (PreH21 : (((@Zlength Int) (times)) = m)) (PreH22 : (((@Zlength Int) (origins)) = m)) (PreH23 : (((@Zlength Int) (destinations)) = m)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH30 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH31 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH32 : (((@Zlength Int) (latest)) = n)) (PreH33 : (((@Zlength Int) (counts)) = n)) (PreH34 : (((@Zlength Int) (arrivals)) = n)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH43 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH44 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) (PreH45 : (MarginalBenefitScan counts latest arrivals i j cnt)) ,
  (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (j < n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= m) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
  “ ((0 : Int) < ((@Znth Int) (i) (current_dist) ((0 : Int)))) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals) ” &&
  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos) ” &&
  “ (MarginalBenefitScan counts latest arrivals i j cnt) ”
  &&  (((( &( "late" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j latest (0 : Int))))
  ** (intArray.missing_i ( &( "late" ) ) j (0 : Int) n latest)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (best ≠ (0 : Int)) ” &&
  “ (pos >= (0 : Int)) ” &&
  “ ((i + 1) >= n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals) ” &&
  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos) ”
  &&  (((d + (pos * sizeof(INT)))) # Int |-> ((Znth pos current_dist (0 : Int))))
  ** (intArray.missing_i d pos (0 : Int) (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (current_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (best : Int) (pos : Int) ,
forall (PreH1 : (best ≠ (0 : Int))) (PreH2 : (pos >= (0 : Int))) (PreH3 : ((i + 1) >= n)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= m)) (PreH11 : ((-1) <= pos)) (PreH12 : (pos < i)) (PreH13 : (2 <= n)) (PreH14 : (n <= 1000)) (PreH15 : (1 <= m)) (PreH16 : (m <= 10000)) (PreH17 : (((@Zlength Int) (dist)) = (n - 1))) (PreH18 : (((@Zlength Int) (times)) = m)) (PreH19 : (((@Zlength Int) (origins)) = m)) (PreH20 : (((@Zlength Int) (destinations)) = m)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH27 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH28 : (((@Zlength Int) (current_dist)) = (n - 1))) (PreH29 : (((@Zlength Int) (latest)) = n)) (PreH30 : (((@Zlength Int) (counts)) = n)) (PreH31 : (((@Zlength Int) (arrivals)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals)) (PreH41 : (EdgeChoicePrefix n current_dist counts latest arrivals i best pos)) ,
  (intArray.full d (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (best ≠ (0 : Int)) ” &&
  “ (pos >= (0 : Int)) ” &&
  “ ((i + 1) >= n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= m) ” &&
  “ ((-1) <= pos) ” &&
  “ (pos < i) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ (((@Zlength Int) (arrivals)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) current_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations current_dist latest counts arrivals) ” &&
  “ (EdgeChoicePrefix n current_dist counts latest arrivals i best pos) ”
  &&  (((d + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i d pos (0 : Int) (n - 1) current_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n new_arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < (n - 1)) ” &&
  “ ((0 : Int) < best) ” &&
  “ (best <= m) ” &&
  “ ((pos + 1) <= i) ” &&
  “ (i <= n) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals) ” &&
  “ (BestBoostChoice n old_dist counts latest old_arrivals best pos) ” &&
  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i) ”
  &&  (((( &( "arr" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i new_arrivals (0 : Int))))
  ** (intArray.missing_i ( &( "arr" ) ) i (0 : Int) n new_arrivals)
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "arr" ) ) n new_arrivals)
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < (n - 1)) ” &&
  “ ((0 : Int) < best) ” &&
  “ (best <= m) ” &&
  “ ((pos + 1) <= i) ” &&
  “ (i <= n) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals) ” &&
  “ (BestBoostChoice n old_dist counts latest old_arrivals best pos) ” &&
  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i) ”
  &&  (((( &( "arr" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "arr" ) ) i (0 : Int) n new_arrivals)
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < (n - 1)) ” &&
  “ ((0 : Int) < best) ” &&
  “ (best <= m) ” &&
  “ ((pos + 1) <= i) ” &&
  “ (i <= n) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals) ” &&
  “ (BestBoostChoice n old_dist counts latest old_arrivals best pos) ” &&
  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i) ”
  &&  (((( &( "arr" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)) (0 : Int))))
  ** (intArray.missing_i ( &( "arr" ) ) i (0 : Int) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (old_dist : (List Int)) (old_arrivals : (List Int)) (new_dist : (List Int)) (new_arrivals : (List Int)) (latest : (List Int)) (counts : (List Int)) (k_2 : Int) (pos : Int) (best : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < k_2)) (PreH3 : (k_2 <= k)) (PreH4 : (k <= 100000)) (PreH5 : ((0 : Int) <= pos)) (PreH6 : (pos < (n - 1))) (PreH7 : ((0 : Int) < best)) (PreH8 : (best <= m)) (PreH9 : ((pos + 1) <= i)) (PreH10 : (i <= n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 1000)) (PreH13 : (1 <= m)) (PreH14 : (m <= 10000)) (PreH15 : (((@Zlength Int) (dist)) = (n - 1))) (PreH16 : (((@Zlength Int) (times)) = m)) (PreH17 : (((@Zlength Int) (origins)) = m)) (PreH18 : (((@Zlength Int) (destinations)) = m)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH26 : (((@Zlength Int) (old_dist)) = (n - 1))) (PreH27 : (((@Zlength Int) (new_dist)) = (n - 1))) (PreH28 : (((@Zlength Int) (old_arrivals)) = n)) (PreH29 : (((@Zlength Int) (new_arrivals)) = n)) (PreH30 : (((@Zlength Int) (latest)) = n)) (PreH31 : (((@Zlength Int) (counts)) = n)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (m)) counts)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals)) (PreH40 : (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals)) (PreH41 : (BestBoostChoice n old_dist counts latest old_arrivals best pos)) (PreH42 : (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i)) ,
  (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100000) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < (n - 1)) ” &&
  “ ((0 : Int) < best) ” &&
  “ (best <= m) ” &&
  “ ((pos + 1) <= i) ” &&
  “ (i <= n) ” &&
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
  “ (((@Zlength Int) (latest)) = n) ” &&
  “ (((@Zlength Int) (counts)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_dist) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) new_dist) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) latest) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000)) latest) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (m)) counts) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) new_arrivals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) new_arrivals) ” &&
  “ (BoosterProgress n m k k_2 dist times origins destinations old_dist latest counts old_arrivals) ” &&
  “ (BestBoostChoice n old_dist counts latest old_arrivals best pos) ” &&
  “ (ArrivalRepairProgress n old_dist old_arrivals new_dist new_arrivals latest pos i) ”
  &&  (((( &( "late" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i latest (0 : Int))))
  ** (intArray.missing_i ( &( "late" ) ) i (0 : Int) n latest)
  ** (intArray.full ( &( "arr" ) ) n ((@replace_Znth Int) (i) (((Znth i new_arrivals (0 : Int)) - 1)) (new_arrivals)))
  ** (intArray.full d (n - 1) new_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full b m destinations)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i destinations (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) m destinations)
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full b m destinations)
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (((( &( "arr" ) ) + (((Znth i destinations (0 : Int)) - 1) * sizeof(INT)))) # Int |-> ((Znth ((Znth i destinations (0 : Int)) - 1) arrivals (0 : Int))))
  ** (intArray.missing_i ( &( "arr" ) ) ((Znth i destinations (0 : Int)) - 1) (0 : Int) n arrivals)
  ** (intArray.full b m destinations)
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)

noncomputable def solve_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist : (List Int)) (times : (List Int)) (origins : (List Int)) (destinations : (List Int)) (n : Int) (m : Int) (k : Int) (d : Int) (t : Int) (a : Int) (b : Int) (final_dist : (List Int)) (latest : (List Int)) (counts : (List Int)) (arrivals : (List Int)) (k_2 : Int) (i : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (i) (destinations) ((0 : Int))) - 1))) (PreH2 : ((((@Znth Int) (i) (destinations) ((0 : Int))) - 1) < n)) (PreH3 : (ans <= INT_MAX)) (PreH4 : (k_2 <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (k_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < m)) (PreH12 : ((0 : Int) <= k_2)) (PreH13 : (k_2 <= k)) (PreH14 : (k <= 100000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : ((0 : Int) <= ans)) (PreH18 : (ans <= (i * 200000))) (PreH19 : (ans <= 2000000000)) (PreH20 : (2 <= n)) (PreH21 : (n <= 1000)) (PreH22 : (1 <= m)) (PreH23 : (m <= 10000)) (PreH24 : (((@Zlength Int) (dist)) = (n - 1))) (PreH25 : (((@Zlength Int) (times)) = m)) (PreH26 : (((@Zlength Int) (origins)) = m)) (PreH27 : (((@Zlength Int) (destinations)) = m)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dist)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dist)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) times)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (100000)) times)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) origins)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (n)) destinations)) (PreH34 : ((@Forall2 Int Int) (LT.lt (α := Int)) origins destinations)) (PreH35 : (OptimizedBusState n m k dist times origins destinations final_dist latest counts arrivals)) (PreH36 : (((@Zlength Int) (arrivals)) = n)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) arrivals)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) arrivals)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) destinations)) (PreH40 : (TravelSumPrefix m times destinations arrivals i ans)) ,
  (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full t m times)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)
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
  &&  (((t + (i * sizeof(INT)))) # Int |-> ((Znth i times (0 : Int))))
  ** (intArray.missing_i t i (0 : Int) m times)
  ** (intArray.full ( &( "arr" ) ) n arrivals)
  ** (intArray.full b m destinations)
  ** (intArray.full d (n - 1) final_dist)
  ** (intArray.full a m origins)
  ** (intArray.full ( &( "late" ) ) n latest)
  ** (intArray.undef_seg ( &( "late" ) ) n 1000)
  ** (intArray.full ( &( "off" ) ) n counts)
  ** (intArray.undef_seg ( &( "off" ) ) n 1000)
  ** (intArray.undef_seg ( &( "arr" ) ) n 1000)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solve_safety_wit_1 : solve_safety_wit_1 (programVariables := programVariables)
  proof_of_solve_safety_wit_2 : solve_safety_wit_2 (programVariables := programVariables)
  proof_of_solve_safety_wit_3 : solve_safety_wit_3 (programVariables := programVariables)
  proof_of_solve_safety_wit_4 : solve_safety_wit_4 (programVariables := programVariables)
  proof_of_solve_safety_wit_5 : solve_safety_wit_5 (programVariables := programVariables)
  proof_of_solve_safety_wit_6 : solve_safety_wit_6 (programVariables := programVariables)
  proof_of_solve_safety_wit_8 : solve_safety_wit_8 (programVariables := programVariables)
  proof_of_solve_safety_wit_10 : solve_safety_wit_10 (programVariables := programVariables)
  proof_of_solve_safety_wit_12 : solve_safety_wit_12 (programVariables := programVariables)
  proof_of_solve_safety_wit_14 : solve_safety_wit_14 (programVariables := programVariables)
  proof_of_solve_safety_wit_15 : solve_safety_wit_15 (programVariables := programVariables)
  proof_of_solve_safety_wit_16 : solve_safety_wit_16 (programVariables := programVariables)
  proof_of_solve_safety_wit_17 : solve_safety_wit_17 (programVariables := programVariables)
  proof_of_solve_safety_wit_18 : solve_safety_wit_18 (programVariables := programVariables)
  proof_of_solve_safety_wit_19 : solve_safety_wit_19 (programVariables := programVariables)
  proof_of_solve_safety_wit_20 : solve_safety_wit_20 (programVariables := programVariables)
  proof_of_solve_safety_wit_21 : solve_safety_wit_21 (programVariables := programVariables)
  proof_of_solve_safety_wit_22 : solve_safety_wit_22 (programVariables := programVariables)
  proof_of_solve_safety_wit_23 : solve_safety_wit_23 (programVariables := programVariables)
  proof_of_solve_safety_wit_24 : solve_safety_wit_24 (programVariables := programVariables)
  proof_of_solve_safety_wit_27 : solve_safety_wit_27 (programVariables := programVariables)
  proof_of_solve_safety_wit_28 : solve_safety_wit_28 (programVariables := programVariables)
  proof_of_solve_safety_wit_29 : solve_safety_wit_29 (programVariables := programVariables)
  proof_of_solve_safety_wit_30 : solve_safety_wit_30 (programVariables := programVariables)
  proof_of_solve_safety_wit_31 : solve_safety_wit_31 (programVariables := programVariables)
  proof_of_solve_safety_wit_32 : solve_safety_wit_32 (programVariables := programVariables)
  proof_of_solve_safety_wit_33 : solve_safety_wit_33 (programVariables := programVariables)
  proof_of_solve_safety_wit_34 : solve_safety_wit_34 (programVariables := programVariables)
  proof_of_solve_safety_wit_35 : solve_safety_wit_35 (programVariables := programVariables)
  proof_of_solve_safety_wit_36 : solve_safety_wit_36 (programVariables := programVariables)
  proof_of_solve_safety_wit_37 : solve_safety_wit_37 (programVariables := programVariables)
  proof_of_solve_safety_wit_38 : solve_safety_wit_38 (programVariables := programVariables)
  proof_of_solve_safety_wit_39 : solve_safety_wit_39 (programVariables := programVariables)
  proof_of_solve_safety_wit_40 : solve_safety_wit_40 (programVariables := programVariables)
  proof_of_solve_safety_wit_41 : solve_safety_wit_41 (programVariables := programVariables)
  proof_of_solve_safety_wit_42 : solve_safety_wit_42 (programVariables := programVariables)
  proof_of_solve_safety_wit_43 : solve_safety_wit_43 (programVariables := programVariables)
  proof_of_solve_safety_wit_44 : solve_safety_wit_44 (programVariables := programVariables)
  proof_of_solve_safety_wit_45 : solve_safety_wit_45 (programVariables := programVariables)
  proof_of_solve_safety_wit_47 : solve_safety_wit_47 (programVariables := programVariables)
  proof_of_solve_safety_wit_48 : solve_safety_wit_48 (programVariables := programVariables)
  proof_of_solve_safety_wit_49 : solve_safety_wit_49 (programVariables := programVariables)
  proof_of_solve_safety_wit_50 : solve_safety_wit_50 (programVariables := programVariables)
  proof_of_solve_safety_wit_51 : solve_safety_wit_51 (programVariables := programVariables)
  proof_of_solve_safety_wit_52 : solve_safety_wit_52 (programVariables := programVariables)
  proof_of_solve_safety_wit_53 : solve_safety_wit_53 (programVariables := programVariables)
  proof_of_solve_safety_wit_54 : solve_safety_wit_54 (programVariables := programVariables)
  proof_of_solve_safety_wit_55 : solve_safety_wit_55 (programVariables := programVariables)
  proof_of_solve_safety_wit_56 : solve_safety_wit_56 (programVariables := programVariables)
  proof_of_solve_safety_wit_58 : solve_safety_wit_58 (programVariables := programVariables)
  proof_of_solve_safety_wit_59 : solve_safety_wit_59 (programVariables := programVariables)
  proof_of_solve_safety_wit_60 : solve_safety_wit_60 (programVariables := programVariables)
  proof_of_solve_safety_wit_62 : solve_safety_wit_62 (programVariables := programVariables)
  proof_of_solve_safety_wit_63 : solve_safety_wit_63 (programVariables := programVariables)
  proof_of_solve_safety_wit_64 : solve_safety_wit_64 (programVariables := programVariables)
  proof_of_solve_safety_wit_65 : solve_safety_wit_65 (programVariables := programVariables)
  proof_of_solve_safety_wit_66 : solve_safety_wit_66 (programVariables := programVariables)
  proof_of_solve_safety_wit_67 : solve_safety_wit_67 (programVariables := programVariables)
  proof_of_solve_safety_wit_68 : solve_safety_wit_68 (programVariables := programVariables)
  proof_of_solve_safety_wit_69 : solve_safety_wit_69 (programVariables := programVariables)
  proof_of_solve_safety_wit_70 : solve_safety_wit_70 (programVariables := programVariables)
  proof_of_solve_safety_wit_71 : solve_safety_wit_71 (programVariables := programVariables)
  proof_of_solve_safety_wit_72 : solve_safety_wit_72 (programVariables := programVariables)
  proof_of_solve_safety_wit_73 : solve_safety_wit_73 (programVariables := programVariables)
  proof_of_solve_safety_wit_74 : solve_safety_wit_74 (programVariables := programVariables)
  proof_of_solve_safety_wit_77 : solve_safety_wit_77 (programVariables := programVariables)
  proof_of_solve_safety_wit_78 : solve_safety_wit_78 (programVariables := programVariables)
  proof_of_solve_safety_wit_79 : solve_safety_wit_79 (programVariables := programVariables)
  proof_of_solve_safety_wit_80 : solve_safety_wit_80 (programVariables := programVariables)
  proof_of_solve_return_wit_1 : solve_return_wit_1 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_6 : solve_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_7 : solve_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_8 : solve_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_9 : solve_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_10 : solve_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_11 : solve_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_12 : solve_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_13 : solve_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_14 : solve_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_15 : solve_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_16 : solve_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_17 : solve_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_18 : solve_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_19 : solve_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_20 : solve_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_21 : solve_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_22 : solve_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_23 : solve_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_24 : solve_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_25 : solve_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_26 : solve_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_27 : solve_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_28 : solve_partial_solve_wit_28 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_29 : solve_partial_solve_wit_29 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_30 : solve_partial_solve_wit_30 (programVariables := programVariables)
  proof_of_solve_safety_wit_7 : solve_safety_wit_7 (programVariables := programVariables)
  proof_of_solve_safety_wit_9 : solve_safety_wit_9 (programVariables := programVariables)
  proof_of_solve_safety_wit_11 : solve_safety_wit_11 (programVariables := programVariables)
  proof_of_solve_safety_wit_13 : solve_safety_wit_13 (programVariables := programVariables)
  proof_of_solve_safety_wit_25 : solve_safety_wit_25 (programVariables := programVariables)
  proof_of_solve_safety_wit_26 : solve_safety_wit_26 (programVariables := programVariables)
  proof_of_solve_safety_wit_46 : solve_safety_wit_46 (programVariables := programVariables)
  proof_of_solve_safety_wit_57 : solve_safety_wit_57 (programVariables := programVariables)
  proof_of_solve_safety_wit_61 : solve_safety_wit_61 (programVariables := programVariables)
  proof_of_solve_safety_wit_75 : solve_safety_wit_75 (programVariables := programVariables)
  proof_of_solve_safety_wit_76 : solve_safety_wit_76 (programVariables := programVariables)
  proof_of_solve_entail_wit_1 : solve_entail_wit_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_2 : solve_entail_wit_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_3 : solve_entail_wit_3 (programVariables := programVariables)
  proof_of_solve_entail_wit_4 : solve_entail_wit_4 (programVariables := programVariables)
  proof_of_solve_entail_wit_5_1 : solve_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_5_2 : solve_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_6 : solve_entail_wit_6 (programVariables := programVariables)
  proof_of_solve_entail_wit_7_1 : solve_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_7_2 : solve_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_7_3 : solve_entail_wit_7_3 (programVariables := programVariables)
  proof_of_solve_entail_wit_7_4 : solve_entail_wit_7_4 (programVariables := programVariables)
  proof_of_solve_entail_wit_8 : solve_entail_wit_8 (programVariables := programVariables)
  proof_of_solve_entail_wit_9 : solve_entail_wit_9 (programVariables := programVariables)
  proof_of_solve_entail_wit_10 : solve_entail_wit_10 (programVariables := programVariables)
  proof_of_solve_entail_wit_11 : solve_entail_wit_11 (programVariables := programVariables)
  proof_of_solve_entail_wit_12_1 : solve_entail_wit_12_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_12_2 : solve_entail_wit_12_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_13_1 : solve_entail_wit_13_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_13_2 : solve_entail_wit_13_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_13_3 : solve_entail_wit_13_3 (programVariables := programVariables)
  proof_of_solve_entail_wit_14 : solve_entail_wit_14 (programVariables := programVariables)
  proof_of_solve_entail_wit_15 : solve_entail_wit_15 (programVariables := programVariables)
  proof_of_solve_entail_wit_16_1 : solve_entail_wit_16_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_16_2 : solve_entail_wit_16_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_17_1 : solve_entail_wit_17_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_17_2 : solve_entail_wit_17_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_17_3 : solve_entail_wit_17_3 (programVariables := programVariables)
  proof_of_solve_entail_wit_18 : solve_entail_wit_18 (programVariables := programVariables)
  proof_of_solve_entail_wit_19 : solve_entail_wit_19 (programVariables := programVariables)
  proof_of_solve_entail_wit_20 : solve_entail_wit_20 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_goal
