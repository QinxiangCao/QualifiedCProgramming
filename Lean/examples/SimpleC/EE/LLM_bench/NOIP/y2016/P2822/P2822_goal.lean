import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program
import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program_spec
import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program
open SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P2822_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def P2822_prepare_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) ,
  ((( &( "width" ) )) # Int |->_)
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** (intArray.full_shape choose_mod ((limit + 1) * (limit + 1)))
  ** (intArray.full_shape «prefix» ((limit + 1) * (limit + 1)))
|--
  “ ((limit + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (limit + 1)) ”

noncomputable def P2822_prepare_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) ,
  ((( &( "width" ) )) # Int |->_)
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** (intArray.full_shape choose_mod ((limit + 1) * (limit + 1)))
  ** (intArray.full_shape «prefix» ((limit + 1) * (limit + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "width" ) )) # Int |-> ((limit + 1)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** (intArray.full_shape choose_mod ((limit + 1) * (limit + 1)))
  ** (intArray.full_shape «prefix» ((limit + 1) * (limit + 1)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= width)) (PreH9 : ((0 : Int) <= (i * width))) (PreH10 : ((i * width) <= (width * width))) (PreH11 : (PascalPrefixTable limit k (i * width) coeff counts)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "index" ) )) # Int |->_)
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "index" ) )) # Int |->_)
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * width)) ”

noncomputable def P2822_prepare_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |->_)
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (j <= limit)) (PreH3 : ((0 : Int) <= limit)) (PreH4 : (limit <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (width = (limit + 1))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= limit)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= width)) (PreH12 : ((0 : Int) <= ((i * width) + j))) (PreH13 : (((i * width) + j) <= (width * width))) (PreH14 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH15 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH16 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH17 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH18 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j <= limit)) (PreH4 : ((0 : Int) <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= limit)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= width)) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) <= (width * width))) (PreH15 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH16 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH17 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH18 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH19 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) ≠ (INT_MIN)) ∨ (k ≠ (-1))) ” &&
  “ (k ≠ (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((INT_MIN) <= ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((((i - 1) * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((i - 1) * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j <= limit)) (PreH4 : ((0 : Int) <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= limit)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= width)) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) <= (width * width))) (PreH15 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH16 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH17 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH18 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH19 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |->_)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |->_)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |->_)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (j <= limit)) (PreH3 : ((0 : Int) <= limit)) (PreH4 : (limit <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (width = (limit + 1))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= limit)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= width)) (PreH12 : ((0 : Int) <= ((i * width) + j))) (PreH13 : (((i * width) + j) <= (width * width))) (PreH14 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH15 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH16 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH17 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH18 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |->_)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (j = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (j = i)) (PreH3 : (j ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (j ≠ i)) (PreH3 : (j ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (j > i)) (PreH3 : (j <= limit)) (PreH4 : ((0 : Int) <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= limit)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= width)) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) <= (width * width))) (PreH15 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH16 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH17 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH18 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH19 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (j ≠ i)) (PreH3 : (j ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (j = i)) (PreH3 : (j ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (j = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j ≠ i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j ≠ i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (j > i)) (PreH3 : (j <= limit)) (PreH4 : ((0 : Int) <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= limit)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= width)) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) <= (width * width))) (PreH15 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH16 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH17 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH18 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH19 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (j = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (j = i)) (PreH3 : (j ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j ≠ i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_43_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_43_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= (1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> (1))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_48_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_48_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_53_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_53_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_58_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_58_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_63_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_63_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_82_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_82_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((i * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * width)) ”

noncomputable def P2822_prepare_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((1 + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_87_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_87_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((i * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_89 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_90 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * width)) ”

noncomputable def P2822_prepare_safety_wit_91 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_92 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_92_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_92_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_93 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((i * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_94 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_95 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * width)) ”

noncomputable def P2822_prepare_safety_wit_96 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_97 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_97_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_97_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_98 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((i * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_99 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_100 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * width)) ”

noncomputable def P2822_prepare_safety_wit_101 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_102 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_102_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_102_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_103 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((((i * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_104 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_105 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * width)) ”

noncomputable def P2822_prepare_safety_wit_106 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_107 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_108 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_109 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_110 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_111 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_112 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_113 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_114 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j ≠ i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_115 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_116 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_117 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j ≠ i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_118 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_119 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_120 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_121 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_122 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j ≠ i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_123 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_124 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_125 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i > (0 : Int))) (PreH4 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j ≠ i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2822_prepare_safety_wit_126 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_127 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_128 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_129 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_130 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def P2822_prepare_safety_wit_131 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_131_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_131_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_132 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((i - 1) * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((i - 1) * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_133 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_134 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_135 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_136 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_137 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> (((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_138 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_138_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_138_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_139 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((i - 1) * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((i - 1) * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_140 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_141 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_142 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_143 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_144 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_145 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_145_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_145_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_146 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((i - 1) * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((i - 1) * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_147 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_148 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_149 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_150 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_151 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "value" ) )) # Int |-> (1))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_152 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”
)

noncomputable def P2822_prepare_safety_wit_152_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))) <= INT_MAX) ”

noncomputable def P2822_prepare_safety_wit_152_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((INT_MIN) <= ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) ”

noncomputable def P2822_prepare_safety_wit_153 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((((i - 1) * width) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((i - 1) * width) + j) - 1)) ”

noncomputable def P2822_prepare_safety_wit_154 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def P2822_prepare_safety_wit_155 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def P2822_prepare_safety_wit_156 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def P2822_prepare_safety_wit_157 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_158 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** ((( &( "count" ) )) # Int |-> ((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int)))))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "value" ) )) # Int |-> ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)))
  ** ((( &( "index" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_159 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) ((((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def P2822_prepare_safety_wit_160 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) ((((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_161 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def P2822_prepare_safety_wit_162 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_163 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def P2822_prepare_safety_wit_164 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_165 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def P2822_prepare_safety_wit_166 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_167 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def P2822_prepare_safety_wit_168 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_169 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def P2822_prepare_safety_wit_170 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_171 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def P2822_prepare_safety_wit_172 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_safety_wit_173 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def P2822_prepare_safety_wit_174 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_prepare_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) ,
  (intArray.full_shape choose_mod ((limit + 1) * (limit + 1)))
  ** (intArray.full_shape «prefix» ((limit + 1) * (limit + 1)))
|--
  EX coeff : (List Int), EX counts : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ ((limit + 1) = (limit + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (limit + 1)) ” &&
  “ ((0 : Int) <= ((0 : Int) * (limit + 1))) ” &&
  “ (((0 : Int) * (limit + 1)) <= ((limit + 1) * (limit + 1))) ” &&
  “ (PascalPrefixTable limit k ((0 : Int) * (limit + 1)) coeff counts) ”
  &&  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) ,
  (intArray.full_shape choose_mod ((limit + 1) * (limit + 1)))
  ** (intArray.full_shape «prefix» ((limit + 1) * (limit + 1)))
|--
  EX coeff : (List Int), EX counts : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (limit + 1)) ” &&
  “ ((0 : Int) <= ((0 : Int) * (limit + 1))) ” &&
  “ (((0 : Int) * (limit + 1)) <= ((limit + 1) * (limit + 1))) ” &&
  “ (PascalPrefixTable limit k ((0 : Int) * (limit + 1)) coeff counts) ”
  &&  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
)

noncomputable def P2822_prepare_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= width)) (PreH9 : ((0 : Int) <= (i * width))) (PreH10 : ((i * width) <= (width * width))) (PreH11 : (PascalPrefixTable limit k (i * width) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= width) ” &&
  “ ((0 : Int) <= ((i * width) + (0 : Int))) ” &&
  “ (((i * width) + (0 : Int)) <= (width * width)) ” &&
  “ (((0 : Int) <= limit) -> (((i * width) + (0 : Int)) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + (0 : Int))) ∧ ((((i - 1) * width) + (0 : Int)) < (width * width)))) ” &&
  “ (((0 : Int) > (0 : Int)) -> (((0 : Int) <= (((i * width) + (0 : Int)) - 1)) ∧ ((((i * width) + (0 : Int)) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ ((0 : Int) > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + (0 : Int)) - 1)) ∧ (((((i - 1) * width) + (0 : Int)) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + (0 : Int)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= width)) (PreH9 : ((0 : Int) <= (i * width))) (PreH10 : ((i * width) <= (width * width))) (PreH11 : (PascalPrefixTable limit k (i * width) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1)) + (0 : Int)) coeff counts) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (0 : Int))) ∧ ((((i - 1) * (limit + 1)) + (0 : Int)) < ((limit + 1) * (limit + 1))))) ” &&
  “ (((0 : Int) <= limit) -> (((i * (limit + 1)) + (0 : Int)) < ((limit + 1) * (limit + 1)))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= width)) (PreH9 : ((0 : Int) <= (i * width))) (PreH10 : ((i * width) <= (width * width))) (PreH11 : (PascalPrefixTable limit k (i * width) coeff counts)) ,
  (PascalPrefixTable limit k ((i * (limit + 1)) + (0 : Int)) coeff counts)

noncomputable def P2822_prepare_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= width)) (PreH9 : ((0 : Int) <= (i * width))) (PreH10 : ((i * width) <= (width * width))) (PreH11 : (PascalPrefixTable limit k (i * width) coeff counts)) ,
  ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (0 : Int))) ∧ ((((i - 1) * (limit + 1)) + (0 : Int)) < ((limit + 1) * (limit + 1)))))

noncomputable def P2822_prepare_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= width)) (PreH9 : ((0 : Int) <= (i * width))) (PreH10 : ((i * width) <= (width * width))) (PreH11 : (PascalPrefixTable limit k (i * width) coeff counts)) ,
  (((0 : Int) <= limit) -> (((i * (limit + 1)) + (0 : Int)) < ((limit + 1) * (limit + 1))))

noncomputable def P2822_prepare_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) ((((1 + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= width) ” &&
  “ ((0 : Int) <= ((i * width) + (j + 1))) ” &&
  “ (((i * width) + (j + 1)) <= (width * width)) ” &&
  “ (((j + 1) <= limit) -> (((i * width) + (j + 1)) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + (j + 1))) ∧ ((((i - 1) * width) + (j + 1)) < (width * width)))) ” &&
  “ (((j + 1) > (0 : Int)) -> (((0 : Int) <= (((i * width) + (j + 1)) - 1)) ∧ ((((i * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ ((j + 1) > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + (j + 1)) - 1)) ∧ (((((i - 1) * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + (j + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1)) + (j + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((0 : Int)) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((((1 + (Znth (((i - 1) * (limit + 1)) + j) counts (0 : Int))) + (Znth (((i * (limit + 1)) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * (limit + 1)) + j) - 1) counts (0 : Int)))) (counts))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (j + 1))) ∧ ((((i - 1) * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1))))) ” &&
  “ (((j + 1) <= limit) -> (((i * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1)))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (PascalPrefixTable limit k ((i * (limit + 1)) + (j + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((0 : Int)) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((((1 + (Znth (((i - 1) * (limit + 1)) + j) counts (0 : Int))) + (Znth (((i * (limit + 1)) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * (limit + 1)) + j) - 1) counts (0 : Int)))) (counts)))

noncomputable def P2822_prepare_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (j + 1))) ∧ ((((i - 1) * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1)))))

noncomputable def P2822_prepare_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (((j + 1) <= limit) -> (((i * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1))))

noncomputable def P2822_prepare_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= width) ” &&
  “ ((0 : Int) <= ((i * width) + (j + 1))) ” &&
  “ (((i * width) + (j + 1)) <= (width * width)) ” &&
  “ (((j + 1) <= limit) -> (((i * width) + (j + 1)) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + (j + 1))) ∧ ((((i - 1) * width) + (j + 1)) < (width * width)))) ” &&
  “ (((j + 1) > (0 : Int)) -> (((0 : Int) <= (((i * width) + (j + 1)) - 1)) ∧ ((((i * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ ((j + 1) > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + (j + 1)) - 1)) ∧ (((((i - 1) * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + (j + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1)) + (j + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((0 : Int)) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) (((((0 : Int) + (Znth (((i - 1) * (limit + 1)) + j) counts (0 : Int))) + (Znth (((i * (limit + 1)) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * (limit + 1)) + j) - 1) counts (0 : Int)))) (counts))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (j + 1))) ∧ ((((i - 1) * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1))))) ” &&
  “ (((j + 1) <= limit) -> (((i * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1)))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (PascalPrefixTable limit k ((i * (limit + 1)) + (j + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((0 : Int)) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) (((((0 : Int) + (Znth (((i - 1) * (limit + 1)) + j) counts (0 : Int))) + (Znth (((i * (limit + 1)) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * (limit + 1)) + j) - 1) counts (0 : Int)))) (counts)))

noncomputable def P2822_prepare_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (j + 1))) ∧ ((((i - 1) * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1)))))

noncomputable def P2822_prepare_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (((j + 1) <= limit) -> (((i * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1))))

noncomputable def P2822_prepare_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= width) ” &&
  “ ((0 : Int) <= ((i * width) + (j + 1))) ” &&
  “ (((i * width) + (j + 1)) <= (width * width)) ” &&
  “ (((j + 1) <= limit) -> (((i * width) + (j + 1)) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + (j + 1))) ∧ ((((i - 1) * width) + (j + 1)) < (width * width)))) ” &&
  “ (((j + 1) > (0 : Int)) -> (((0 : Int) <= (((i * width) + (j + 1)) - 1)) ∧ ((((i * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ ((j + 1) > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + (j + 1)) - 1)) ∧ (((((i - 1) * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + (j + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1)) + (i + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + i)) (1) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + i)) (((((0 : Int) + (Znth (((i - 1) * (limit + 1)) + i) counts (0 : Int))) + (Znth (((i * (limit + 1)) + i) - 1) counts (0 : Int))) - (Znth ((((i - 1) * (limit + 1)) + i) - 1) counts (0 : Int)))) (counts))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (i + 1))) ∧ ((((i - 1) * (limit + 1)) + (i + 1)) < ((limit + 1) * (limit + 1))))) ” &&
  “ (((i + 1) <= limit) -> (((i * (limit + 1)) + (i + 1)) < ((limit + 1) * (limit + 1)))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (PascalPrefixTable limit k ((i * (limit + 1)) + (i + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + i)) (1) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + i)) (((((0 : Int) + (Znth (((i - 1) * (limit + 1)) + i) counts (0 : Int))) + (Znth (((i * (limit + 1)) + i) - 1) counts (0 : Int))) - (Znth ((((i - 1) * (limit + 1)) + i) - 1) counts (0 : Int)))) (counts)))

noncomputable def P2822_prepare_entail_wit_3_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (i + 1))) ∧ ((((i - 1) * (limit + 1)) + (i + 1)) < ((limit + 1) * (limit + 1)))))

noncomputable def P2822_prepare_entail_wit_3_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (((i + 1) <= limit) -> (((i * (limit + 1)) + (i + 1)) < ((limit + 1) * (limit + 1))))

noncomputable def P2822_prepare_entail_wit_3_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int))) + (Znth (((i * width) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= width) ” &&
  “ ((0 : Int) <= ((i * width) + (j + 1))) ” &&
  “ (((i * width) + (j + 1)) <= (width * width)) ” &&
  “ (((j + 1) <= limit) -> (((i * width) + (j + 1)) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + (j + 1))) ∧ ((((i - 1) * width) + (j + 1)) < (width * width)))) ” &&
  “ (((j + 1) > (0 : Int)) -> (((0 : Int) <= (((i * width) + (j + 1)) - 1)) ∧ ((((i * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ ((j + 1) > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + (j + 1)) - 1)) ∧ (((((i - 1) * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + (j + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1)) + (j + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((Z.rem ((Znth ((((i - 1) * (limit + 1)) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * (limit + 1)) + j) coeff (0 : Int))) k)) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) (((((0 : Int) + (Znth (((i - 1) * (limit + 1)) + j) counts (0 : Int))) + (Znth (((i * (limit + 1)) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * (limit + 1)) + j) - 1) counts (0 : Int)))) (counts))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (j + 1))) ∧ ((((i - 1) * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1))))) ” &&
  “ (((j + 1) <= limit) -> (((i * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1)))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_3_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (PascalPrefixTable limit k ((i * (limit + 1)) + (j + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((Z.rem ((Znth ((((i - 1) * (limit + 1)) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * (limit + 1)) + j) coeff (0 : Int))) k)) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) (((((0 : Int) + (Znth (((i - 1) * (limit + 1)) + j) counts (0 : Int))) + (Znth (((i * (limit + 1)) + j) - 1) counts (0 : Int))) - (Znth ((((i - 1) * (limit + 1)) + j) - 1) counts (0 : Int)))) (counts)))

noncomputable def P2822_prepare_entail_wit_3_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + (j + 1))) ∧ ((((i - 1) * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1)))))

noncomputable def P2822_prepare_entail_wit_3_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (((j + 1) <= limit) -> (((i * (limit + 1)) + (j + 1)) < ((limit + 1) * (limit + 1))))

noncomputable def P2822_prepare_entail_wit_3_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= width) ” &&
  “ ((0 : Int) <= ((i * width) + (j + 1))) ” &&
  “ (((i * width) + (j + 1)) <= (width * width)) ” &&
  “ (((j + 1) <= limit) -> (((i * width) + (j + 1)) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + (j + 1))) ∧ ((((i - 1) * width) + (j + 1)) < (width * width)))) ” &&
  “ (((j + 1) > (0 : Int)) -> (((0 : Int) <= (((i * width) + (j + 1)) - 1)) ∧ ((((i * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ ((j + 1) > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + (j + 1)) - 1)) ∧ (((((i - 1) * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + (j + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1)) + ((0 : Int) + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + (0 : Int))) (1) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + (0 : Int))) ((0 : Int)) (counts))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_3_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (PascalPrefixTable limit k ((i * (limit + 1)) + ((0 : Int) + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + (0 : Int))) (1) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + (0 : Int))) ((0 : Int)) (counts)))

noncomputable def P2822_prepare_entail_wit_3_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((0 : Int) + (Znth (((i * width) + j) - 1) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= width) ” &&
  “ ((0 : Int) <= ((i * width) + (j + 1))) ” &&
  “ (((i * width) + (j + 1)) <= (width * width)) ” &&
  “ (((j + 1) <= limit) -> (((i * width) + (j + 1)) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + (j + 1))) ∧ ((((i - 1) * width) + (j + 1)) < (width * width)))) ” &&
  “ (((j + 1) > (0 : Int)) -> (((0 : Int) <= (((i * width) + (j + 1)) - 1)) ∧ ((((i * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ ((j + 1) > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + (j + 1)) - 1)) ∧ (((((i - 1) * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + (j + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1)) + (j + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((0 : Int)) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) (((0 : Int) + (Znth (((i * (limit + 1)) + j) - 1) counts (0 : Int)))) (counts))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_3_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (PascalPrefixTable limit k ((i * (limit + 1)) + (j + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) ((0 : Int)) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + j)) (((0 : Int) + (Znth (((i * (limit + 1)) + j) - 1) counts (0 : Int)))) (counts)))

noncomputable def P2822_prepare_entail_wit_3_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) ((@replace_Znth Int) (((i * width) + j)) (((0 : Int) + (Znth (((i - 1) * width) + j) counts (0 : Int)))) (counts)))
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= width) ” &&
  “ ((0 : Int) <= ((i * width) + (j + 1))) ” &&
  “ (((i * width) + (j + 1)) <= (width * width)) ” &&
  “ (((j + 1) <= limit) -> (((i * width) + (j + 1)) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + (j + 1))) ∧ ((((i - 1) * width) + (j + 1)) < (width * width)))) ” &&
  “ (((j + 1) > (0 : Int)) -> (((0 : Int) <= (((i * width) + (j + 1)) - 1)) ∧ ((((i * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ ((j + 1) > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + (j + 1)) - 1)) ∧ (((((i - 1) * width) + (j + 1)) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + (j + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i * (limit + 1)) + ((0 : Int) + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + (0 : Int))) (1) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + (0 : Int))) (((0 : Int) + (Znth (((i - 1) * (limit + 1)) + (0 : Int)) counts (0 : Int)))) (counts))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + ((0 : Int) + 1))) ∧ ((((i - 1) * (limit + 1)) + ((0 : Int) + 1)) < ((limit + 1) * (limit + 1))))) ” &&
  “ ((((0 : Int) + 1) <= limit) -> (((i * (limit + 1)) + ((0 : Int) + 1)) < ((limit + 1) * (limit + 1)))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_3_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (PascalPrefixTable limit k ((i * (limit + 1)) + ((0 : Int) + 1)) ((@replace_Znth Int) (((i * (limit + 1)) + (0 : Int))) (1) (coeff)) ((@replace_Znth Int) (((i * (limit + 1)) + (0 : Int))) (((0 : Int) + (Znth (((i - 1) * (limit + 1)) + (0 : Int)) counts (0 : Int)))) (counts)))

noncomputable def P2822_prepare_entail_wit_3_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * (limit + 1)) + ((0 : Int) + 1))) ∧ ((((i - 1) * (limit + 1)) + ((0 : Int) + 1)) < ((limit + 1) * (limit + 1)))))

noncomputable def P2822_prepare_entail_wit_3_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  ((((0 : Int) + 1) <= limit) -> (((i * (limit + 1)) + ((0 : Int) + 1)) < ((limit + 1) * (limit + 1))))

noncomputable def P2822_prepare_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= width) ” &&
  “ ((0 : Int) <= ((i + 1) * width)) ” &&
  “ (((i + 1) * width) <= (width * width)) ” &&
  “ (PascalPrefixTable limit k ((i + 1) * width) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod (width * width) coeff_2)
  ** (intArray.full «prefix» (width * width) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  TT && emp 
|--
  “ (PascalPrefixTable limit k ((i + 1) * (limit + 1)) coeff counts) ” &&
  “ (((i + 1) * (limit + 1)) <= ((limit + 1) * (limit + 1))) ”
  &&  emp
)

noncomputable def P2822_prepare_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (PascalPrefixTable limit k ((i + 1) * (limit + 1)) coeff counts)

noncomputable def P2822_prepare_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= limit)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= width)) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) <= (width * width))) (PreH13 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH14 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH15 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH16 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH17 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (((i + 1) * (limit + 1)) <= ((limit + 1) * (limit + 1)))

noncomputable def P2822_prepare_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i > limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= width)) (PreH9 : ((0 : Int) <= (i * width))) (PreH10 : ((i * width) <= (width * width))) (PreH11 : (PascalPrefixTable limit k (i * width) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff_2)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts_2)
) ∨
(
forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i > limit)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (limit + 1))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= width)) (PreH9 : ((0 : Int) <= (i * width))) (PreH10 : ((i * width) <= (width * width))) (PreH11 : (PascalPrefixTable limit k (i * width) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff_2)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts_2)
)

noncomputable def P2822_prepare_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((choose_mod + (((((i - 1) * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int))))
  ** (intArray.missing_i choose_mod ((((i - 1) * width) + j) - 1) (0 : Int) (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)

noncomputable def P2822_prepare_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((choose_mod + ((((i - 1) * width) + j) * sizeof(INT)))) # Int |-> ((Znth (((i - 1) * width) + j) coeff (0 : Int))))
  ** (intArray.missing_i choose_mod (((i - 1) * width) + j) (0 : Int) (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)

noncomputable def P2822_prepare_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j <= limit)) (PreH4 : ((0 : Int) <= limit)) (PreH5 : (limit <= 2000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 21)) (PreH8 : (width = (limit + 1))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= limit)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= width)) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) <= (width * width))) (PreH15 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH16 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH17 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH18 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH19 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (j = (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((choose_mod + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i choose_mod ((i * width) + j) (0 : Int) (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)

noncomputable def P2822_prepare_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (j = i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((choose_mod + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i choose_mod ((i * width) + j) (0 : Int) (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)

noncomputable def P2822_prepare_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ i)) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((choose_mod + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i choose_mod ((i * width) + j) (0 : Int) (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)

noncomputable def P2822_prepare_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (j <= limit)) (PreH3 : ((0 : Int) <= limit)) (PreH4 : (limit <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (width = (limit + 1))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= limit)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= width)) (PreH12 : ((0 : Int) <= ((i * width) + j))) (PreH13 : (((i * width) + j) <= (width * width))) (PreH14 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH15 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH16 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH17 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH18 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (j > i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((choose_mod + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i choose_mod ((i * width) + j) (0 : Int) (width * width) coeff)
  ** (intArray.full «prefix» (width * width) counts)

noncomputable def P2822_prepare_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (i > (0 : Int)) ” &&
  “ ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i - 1) * width) + j) * sizeof(INT)))) # Int |-> ((Znth (((i - 1) * width) + j) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i - 1) * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j > i)) (PreH3 : (j > i)) (PreH4 : (j <= limit)) (PreH5 : ((0 : Int) <= limit)) (PreH6 : (limit <= 2000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : (width = (limit + 1))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= limit)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= width)) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) <= (width * width))) (PreH16 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH17 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH18 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH19 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH20 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (i > (0 : Int)) ” &&
  “ (j > i) ” &&
  “ (j > i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i - 1) * width) + j) * sizeof(INT)))) # Int |-> ((Znth (((i - 1) * width) + j) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i - 1) * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (i > (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j = (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i - 1) * width) + j) * sizeof(INT)))) # Int |-> ((Znth (((i - 1) * width) + j) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i - 1) * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : (j <= i)) (PreH3 : (j = i)) (PreH4 : (j ≠ (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (i > (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j = i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i - 1) * width) + j) * sizeof(INT)))) # Int |-> ((Znth (((i - 1) * width) + j) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i - 1) * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i > (0 : Int))) (PreH2 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j ≠ i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (i > (0 : Int)) ” &&
  “ ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i - 1) * width) + j) * sizeof(INT)))) # Int |-> ((Znth (((i - 1) * width) + j) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i - 1) * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth (((i * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > i) ” &&
  “ (j > i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth (((i * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= i)) (PreH4 : (j = i)) (PreH5 : (j ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j = i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth (((i * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j ≠ i)) (PreH6 : (j ≠ (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth (((i * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : (j > i)) (PreH4 : (j > i)) (PreH5 : (j <= limit)) (PreH6 : ((0 : Int) <= limit)) (PreH7 : (limit <= 2000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : (width = (limit + 1))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= limit)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= width)) (PreH15 : ((0 : Int) <= ((i * width) + j))) (PreH16 : (((i * width) + j) <= (width * width))) (PreH17 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH18 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH19 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH20 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH21 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (j > (0 : Int)) ” &&
  “ (i <= (0 : Int)) ” &&
  “ (j > i) ” &&
  “ (j > i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + ((((i * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth (((i * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» (((i * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((((i - 1) * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» ((((i - 1) * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > i) ” &&
  “ (j > i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((((i - 1) * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» ((((i - 1) * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j = i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((((i - 1) * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» ((((i - 1) * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((((i - 1) * width) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth ((((i - 1) * width) + j) - 1) counts (0 : Int))))
  ** (intArray.missing_i «prefix» ((((i - 1) * width) + j) - 1) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) = (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «prefix» ((i * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j > i)) (PreH6 : (j > i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > i) ” &&
  “ (j > i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «prefix» ((i * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = i)) (PreH7 : (j ≠ (0 : Int))) (PreH8 : (j <= i)) (PreH9 : (j <= limit)) (PreH10 : ((0 : Int) <= limit)) (PreH11 : (limit <= 2000)) (PreH12 : (2 <= k)) (PreH13 : (k <= 21)) (PreH14 : (width = (limit + 1))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= limit)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= width)) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) <= (width * width))) (PreH21 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH22 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH23 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH24 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH25 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j = i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «prefix» ((i * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j > (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j ≠ i)) (PreH8 : (j ≠ (0 : Int))) (PreH9 : (j <= i)) (PreH10 : (j <= limit)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= 2000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 21)) (PreH15 : (width = (limit + 1))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= limit)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= width)) (PreH20 : ((0 : Int) <= ((i * width) + j))) (PreH21 : (((i * width) + j) <= (width * width))) (PreH22 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH23 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH24 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH25 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH26 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))
|--
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k) ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j ≠ i) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «prefix» ((i * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((Z.rem ((Znth ((((i - 1) * width) + j) - 1) coeff (0 : Int)) + (Znth (((i - 1) * width) + j) coeff (0 : Int))) k)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j <= i)) (PreH5 : (j = (0 : Int))) (PreH6 : (j <= i)) (PreH7 : (j <= limit)) (PreH8 : ((0 : Int) <= limit)) (PreH9 : (limit <= 2000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 21)) (PreH12 : (width = (limit + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= limit)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= width)) (PreH17 : ((0 : Int) <= ((i * width) + j))) (PreH18 : (((i * width) + j) <= (width * width))) (PreH19 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH20 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH21 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH22 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH23 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
  ** (intArray.full «prefix» (width * width) counts)
|--
  “ (i <= (0 : Int)) ” &&
  “ (j <= (0 : Int)) ” &&
  “ (i <= (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j = (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «prefix» ((i * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : (j > i)) (PreH5 : (j > i)) (PreH6 : (j <= limit)) (PreH7 : ((0 : Int) <= limit)) (PreH8 : (limit <= 2000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 21)) (PreH11 : (width = (limit + 1))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= limit)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= width)) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) <= (width * width))) (PreH18 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH19 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH20 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH21 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH22 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))
|--
  “ (i <= (0 : Int)) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i <= (0 : Int)) ” &&
  “ (j > i) ” &&
  “ (j > i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «prefix» ((i * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) ((0 : Int)) (coeff)))

noncomputable def P2822_prepare_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i > (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : (i > (0 : Int))) (PreH5 : (j <= i)) (PreH6 : (j = (0 : Int))) (PreH7 : (j <= i)) (PreH8 : (j <= limit)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= 2000)) (PreH11 : (2 <= k)) (PreH12 : (k <= 21)) (PreH13 : (width = (limit + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= limit)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= width)) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) <= (width * width))) (PreH20 : ((j <= limit) -> (((i * width) + j) < (width * width)))) (PreH21 : ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width))))) (PreH22 : ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width))))) (PreH23 : (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width))))) (PreH24 : (PascalPrefixTable limit k ((i * width) + j) coeff counts)) ,
  (intArray.full «prefix» (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))
|--
  “ (j <= (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j <= (0 : Int)) ” &&
  “ (i > (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j = (0 : Int)) ” &&
  “ (j <= i) ” &&
  “ (j <= limit) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ (width = (limit + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= limit) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= width) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) <= (width * width)) ” &&
  “ ((j <= limit) -> (((i * width) + j) < (width * width))) ” &&
  “ ((i > (0 : Int)) -> (((0 : Int) <= (((i - 1) * width) + j)) ∧ ((((i - 1) * width) + j) < (width * width)))) ” &&
  “ ((j > (0 : Int)) -> (((0 : Int) <= (((i * width) + j) - 1)) ∧ ((((i * width) + j) - 1) < (width * width)))) ” &&
  “ (((i > (0 : Int)) ∧ (j > (0 : Int))) -> (((0 : Int) <= ((((i - 1) * width) + j) - 1)) ∧ (((((i - 1) * width) + j) - 1) < (width * width)))) ” &&
  “ (PascalPrefixTable limit k ((i * width) + j) coeff counts) ”
  &&  (((«prefix» + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i «prefix» ((i * width) + j) (0 : Int) (width * width) counts)
  ** (intArray.full choose_mod (width * width) ((@replace_Znth Int) (((i * width) + j)) (1) (coeff)))

noncomputable def P2822_query_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (counts : (List Int)) (k : Int) (n : Int) (m : Int) (limit : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int))))) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
|--
  “ (((n * (limit + 1)) + m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n * (limit + 1)) + m)) ”

noncomputable def P2822_query_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (counts : (List Int)) (k : Int) (n : Int) (m : Int) (limit : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int))))) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
|--
  “ ((n * (limit + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n * (limit + 1))) ”

noncomputable def P2822_query_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (counts : (List Int)) (k : Int) (n : Int) (m : Int) (limit : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int))))) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
|--
  “ ((limit + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (limit + 1)) ”

noncomputable def P2822_query_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (counts : (List Int)) (k : Int) (n : Int) (m : Int) (limit : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int))))) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_query_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (counts : (List Int)) (k : Int) (n : Int) (m : Int) (limit : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int))))) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
|--
  “ (BinomialRectangleCount n m k (Znth ((n * (limit + 1)) + m) counts (0 : Int))) ”
  &&  (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
) ∨
(
forall (counts : (List Int)) (k : Int) (n : Int) (m : Int) (limit : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int))))) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  TT && emp 
|--
  “ (BinomialRectangleCount n m k (Znth ((n * (limit + 1)) + m) counts (0 : Int))) ”
  &&  emp
)

noncomputable def P2822_query_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (counts : (List Int)) (k : Int) (n : Int) (m : Int) (limit : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int))))) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (BinomialRectangleCount n m k (Znth ((n * (limit + 1)) + m) counts (0 : Int)))

noncomputable def P2822_query_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (counts : (List Int)) (k : Int) (n : Int) (m : Int) (limit : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int))))) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
|--
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= limit) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= limit) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r <= limit)) ∧ ((0 : Int) <= c)) ∧ (c <= limit)) -> (BinomialRectangleCount r c k (Znth ((r * (limit + 1)) + c) counts (0 : Int)))) ” &&
  “ ((0 : Int) <= ((n * (limit + 1)) + m)) ” &&
  “ (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1))) ”
  &&  (((«prefix» + (((n * (limit + 1)) + m) * sizeof(INT)))) # Int |-> ((Znth ((n * (limit + 1)) + m) counts (0 : Int))))
  ** (intArray.missing_i «prefix» ((n * (limit + 1)) + m) (0 : Int) ((limit + 1) * (limit + 1)) counts)

noncomputable def P2822_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) ,
forall (PreH1 : (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= limit)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
|--
  “ (((n * (limit + 1)) + m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n * (limit + 1)) + m)) ”

noncomputable def P2822_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) ,
forall (PreH1 : (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= limit)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
|--
  “ ((n * (limit + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n * (limit + 1))) ”

noncomputable def P2822_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) ,
forall (PreH1 : (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= limit)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
|--
  “ ((limit + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (limit + 1)) ”

noncomputable def P2822_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) ,
forall (PreH1 : (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= limit)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "choose_mod" ) )) # Ptr |-> (choose_mod))
  ** ((( &( "prefix" ) )) # Ptr |-> («prefix»))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2822_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (m : Int) (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) ,
forall (PreH1 : (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= limit)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
  ** (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)
|--
  EX coeff_2 : (List Int), EX counts_2 : (List Int),
  “ (BinomialRectangleCount n m k (Znth ((n * (limit + 1)) + m) counts (0 : Int))) ” &&
  “ (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff_2 counts_2) ”
  &&  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff_2)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts_2)
) ∨
(
forall (n : Int) (m : Int) (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) ,
forall (PreH1 : (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= limit)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  TT && emp 
|--
  “ (BinomialRectangleCount n m k (Znth ((n * (limit + 1)) + m) counts (0 : Int))) ”
  &&  emp
)

noncomputable def P2822_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (limit : Int) (k : Int) (coeff : (List Int)) (counts : (List Int)) ,
forall (PreH1 : (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= limit)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (BinomialRectangleCount n m k (Znth ((n * (limit + 1)) + m) counts (0 : Int)))

noncomputable def P2822_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) ,
forall (PreH1 : ((0 : Int) <= limit)) (PreH2 : (limit <= 2000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= limit)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= limit)) (PreH7 : (2 <= k)) (PreH8 : (k <= 21)) (PreH9 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH10 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full_shape choose_mod ((limit + 1) * (limit + 1)))
  ** (intArray.full_shape «prefix» ((limit + 1) * (limit + 1)))
|--
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= limit) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= limit) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ ((0 : Int) <= ((n * (limit + 1)) + m)) ” &&
  “ (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1))) ”
  &&  (intArray.full_shape choose_mod ((limit + 1) * (limit + 1)))
  ** (intArray.full_shape «prefix» ((limit + 1) * (limit + 1)))

noncomputable def P2822_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (limit : Int) (k : Int) (choose_mod : Int) («prefix» : Int) (coeff : (List Int)) (counts : (List Int)) ,
forall (PreH1 : (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts)) (PreH2 : ((0 : Int) <= limit)) (PreH3 : (limit <= 2000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= limit)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= limit)) (PreH8 : (2 <= k)) (PreH9 : (k <= 21)) (PreH10 : ((0 : Int) <= ((n * (limit + 1)) + m))) (PreH11 : (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1)))) ,
  (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)
  ** (intArray.full «prefix» ((limit + 1) * (limit + 1)) counts)
|--
  “ (PascalPrefixTable limit k ((limit + 1) * (limit + 1)) coeff counts) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 2000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= limit) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= limit) ” &&
  “ (2 <= k) ” &&
  “ (k <= 21) ” &&
  “ ((0 : Int) <= ((n * (limit + 1)) + m)) ” &&
  “ (((n * (limit + 1)) + m) < ((limit + 1) * (limit + 1))) ”
  &&  (((«prefix» + (((n * (limit + 1)) + m) * sizeof(INT)))) # Int |-> ((Znth ((n * (limit + 1)) + m) counts (0 : Int))))
  ** (intArray.missing_i «prefix» ((n * (limit + 1)) + m) (0 : Int) ((limit + 1) * (limit + 1)) counts)
  ** (intArray.full choose_mod ((limit + 1) * (limit + 1)) coeff)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_P2822_prepare_safety_wit_1 : P2822_prepare_safety_wit_1 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_2 : P2822_prepare_safety_wit_2 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_3 : P2822_prepare_safety_wit_3 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_4 : P2822_prepare_safety_wit_4 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_5 : P2822_prepare_safety_wit_5 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_6 : P2822_prepare_safety_wit_6 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_7 : P2822_prepare_safety_wit_7 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_8 : P2822_prepare_safety_wit_8 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_9 : P2822_prepare_safety_wit_9 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_10 : P2822_prepare_safety_wit_10 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_11 : P2822_prepare_safety_wit_11 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_13 : P2822_prepare_safety_wit_13 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_14 : P2822_prepare_safety_wit_14 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_15 : P2822_prepare_safety_wit_15 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_16 : P2822_prepare_safety_wit_16 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_17 : P2822_prepare_safety_wit_17 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_18 : P2822_prepare_safety_wit_18 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_19 : P2822_prepare_safety_wit_19 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_20 : P2822_prepare_safety_wit_20 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_21 : P2822_prepare_safety_wit_21 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_22 : P2822_prepare_safety_wit_22 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_23 : P2822_prepare_safety_wit_23 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_24 : P2822_prepare_safety_wit_24 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_25 : P2822_prepare_safety_wit_25 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_26 : P2822_prepare_safety_wit_26 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_27 : P2822_prepare_safety_wit_27 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_28 : P2822_prepare_safety_wit_28 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_29 : P2822_prepare_safety_wit_29 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_30 : P2822_prepare_safety_wit_30 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_31 : P2822_prepare_safety_wit_31 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_32 : P2822_prepare_safety_wit_32 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_33 : P2822_prepare_safety_wit_33 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_34 : P2822_prepare_safety_wit_34 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_35 : P2822_prepare_safety_wit_35 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_36 : P2822_prepare_safety_wit_36 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_37 : P2822_prepare_safety_wit_37 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_38 : P2822_prepare_safety_wit_38 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_39 : P2822_prepare_safety_wit_39 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_40 : P2822_prepare_safety_wit_40 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_41 : P2822_prepare_safety_wit_41 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_42 : P2822_prepare_safety_wit_42 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_44 : P2822_prepare_safety_wit_44 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_45 : P2822_prepare_safety_wit_45 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_46 : P2822_prepare_safety_wit_46 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_47 : P2822_prepare_safety_wit_47 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_49 : P2822_prepare_safety_wit_49 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_50 : P2822_prepare_safety_wit_50 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_51 : P2822_prepare_safety_wit_51 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_52 : P2822_prepare_safety_wit_52 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_54 : P2822_prepare_safety_wit_54 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_55 : P2822_prepare_safety_wit_55 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_56 : P2822_prepare_safety_wit_56 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_57 : P2822_prepare_safety_wit_57 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_59 : P2822_prepare_safety_wit_59 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_60 : P2822_prepare_safety_wit_60 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_61 : P2822_prepare_safety_wit_61 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_62 : P2822_prepare_safety_wit_62 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_64 : P2822_prepare_safety_wit_64 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_65 : P2822_prepare_safety_wit_65 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_66 : P2822_prepare_safety_wit_66 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_67 : P2822_prepare_safety_wit_67 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_68 : P2822_prepare_safety_wit_68 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_69 : P2822_prepare_safety_wit_69 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_70 : P2822_prepare_safety_wit_70 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_71 : P2822_prepare_safety_wit_71 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_72 : P2822_prepare_safety_wit_72 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_73 : P2822_prepare_safety_wit_73 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_74 : P2822_prepare_safety_wit_74 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_75 : P2822_prepare_safety_wit_75 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_76 : P2822_prepare_safety_wit_76 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_77 : P2822_prepare_safety_wit_77 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_78 : P2822_prepare_safety_wit_78 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_79 : P2822_prepare_safety_wit_79 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_80 : P2822_prepare_safety_wit_80 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_81 : P2822_prepare_safety_wit_81 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_83 : P2822_prepare_safety_wit_83 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_84 : P2822_prepare_safety_wit_84 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_85 : P2822_prepare_safety_wit_85 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_86 : P2822_prepare_safety_wit_86 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_88 : P2822_prepare_safety_wit_88 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_89 : P2822_prepare_safety_wit_89 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_90 : P2822_prepare_safety_wit_90 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_91 : P2822_prepare_safety_wit_91 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_93 : P2822_prepare_safety_wit_93 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_94 : P2822_prepare_safety_wit_94 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_95 : P2822_prepare_safety_wit_95 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_96 : P2822_prepare_safety_wit_96 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_98 : P2822_prepare_safety_wit_98 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_99 : P2822_prepare_safety_wit_99 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_100 : P2822_prepare_safety_wit_100 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_101 : P2822_prepare_safety_wit_101 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_103 : P2822_prepare_safety_wit_103 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_104 : P2822_prepare_safety_wit_104 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_105 : P2822_prepare_safety_wit_105 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_106 : P2822_prepare_safety_wit_106 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_107 : P2822_prepare_safety_wit_107 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_108 : P2822_prepare_safety_wit_108 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_109 : P2822_prepare_safety_wit_109 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_110 : P2822_prepare_safety_wit_110 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_111 : P2822_prepare_safety_wit_111 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_112 : P2822_prepare_safety_wit_112 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_113 : P2822_prepare_safety_wit_113 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_114 : P2822_prepare_safety_wit_114 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_115 : P2822_prepare_safety_wit_115 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_116 : P2822_prepare_safety_wit_116 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_117 : P2822_prepare_safety_wit_117 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_118 : P2822_prepare_safety_wit_118 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_119 : P2822_prepare_safety_wit_119 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_120 : P2822_prepare_safety_wit_120 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_121 : P2822_prepare_safety_wit_121 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_122 : P2822_prepare_safety_wit_122 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_123 : P2822_prepare_safety_wit_123 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_124 : P2822_prepare_safety_wit_124 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_125 : P2822_prepare_safety_wit_125 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_126 : P2822_prepare_safety_wit_126 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_127 : P2822_prepare_safety_wit_127 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_128 : P2822_prepare_safety_wit_128 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_129 : P2822_prepare_safety_wit_129 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_130 : P2822_prepare_safety_wit_130 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_132 : P2822_prepare_safety_wit_132 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_133 : P2822_prepare_safety_wit_133 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_134 : P2822_prepare_safety_wit_134 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_135 : P2822_prepare_safety_wit_135 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_136 : P2822_prepare_safety_wit_136 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_137 : P2822_prepare_safety_wit_137 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_139 : P2822_prepare_safety_wit_139 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_140 : P2822_prepare_safety_wit_140 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_141 : P2822_prepare_safety_wit_141 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_142 : P2822_prepare_safety_wit_142 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_143 : P2822_prepare_safety_wit_143 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_144 : P2822_prepare_safety_wit_144 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_146 : P2822_prepare_safety_wit_146 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_147 : P2822_prepare_safety_wit_147 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_148 : P2822_prepare_safety_wit_148 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_149 : P2822_prepare_safety_wit_149 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_150 : P2822_prepare_safety_wit_150 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_151 : P2822_prepare_safety_wit_151 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_153 : P2822_prepare_safety_wit_153 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_154 : P2822_prepare_safety_wit_154 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_155 : P2822_prepare_safety_wit_155 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_156 : P2822_prepare_safety_wit_156 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_157 : P2822_prepare_safety_wit_157 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_158 : P2822_prepare_safety_wit_158 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_159 : P2822_prepare_safety_wit_159 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_160 : P2822_prepare_safety_wit_160 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_161 : P2822_prepare_safety_wit_161 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_162 : P2822_prepare_safety_wit_162 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_163 : P2822_prepare_safety_wit_163 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_164 : P2822_prepare_safety_wit_164 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_165 : P2822_prepare_safety_wit_165 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_166 : P2822_prepare_safety_wit_166 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_167 : P2822_prepare_safety_wit_167 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_168 : P2822_prepare_safety_wit_168 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_169 : P2822_prepare_safety_wit_169 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_170 : P2822_prepare_safety_wit_170 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_171 : P2822_prepare_safety_wit_171 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_172 : P2822_prepare_safety_wit_172 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_173 : P2822_prepare_safety_wit_173 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_174 : P2822_prepare_safety_wit_174 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_1 : P2822_prepare_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_2 : P2822_prepare_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_3 : P2822_prepare_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_4 : P2822_prepare_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_5 : P2822_prepare_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_6 : P2822_prepare_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_7 : P2822_prepare_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_8 : P2822_prepare_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_9 : P2822_prepare_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_10 : P2822_prepare_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_11 : P2822_prepare_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_12 : P2822_prepare_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_13 : P2822_prepare_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_14 : P2822_prepare_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_15 : P2822_prepare_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_16 : P2822_prepare_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_17 : P2822_prepare_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_18 : P2822_prepare_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_19 : P2822_prepare_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_20 : P2822_prepare_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_21 : P2822_prepare_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_22 : P2822_prepare_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_23 : P2822_prepare_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_24 : P2822_prepare_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_25 : P2822_prepare_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_26 : P2822_prepare_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_P2822_prepare_partial_solve_wit_27 : P2822_prepare_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_P2822_query_safety_wit_1 : P2822_query_safety_wit_1 (programVariables := programVariables)
  proof_of_P2822_query_safety_wit_2 : P2822_query_safety_wit_2 (programVariables := programVariables)
  proof_of_P2822_query_safety_wit_3 : P2822_query_safety_wit_3 (programVariables := programVariables)
  proof_of_P2822_query_safety_wit_4 : P2822_query_safety_wit_4 (programVariables := programVariables)
  proof_of_P2822_query_partial_solve_wit_1 : P2822_query_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_P2822_safety_wit_1 : P2822_safety_wit_1 (programVariables := programVariables)
  proof_of_P2822_safety_wit_2 : P2822_safety_wit_2 (programVariables := programVariables)
  proof_of_P2822_safety_wit_3 : P2822_safety_wit_3 (programVariables := programVariables)
  proof_of_P2822_safety_wit_4 : P2822_safety_wit_4 (programVariables := programVariables)
  proof_of_P2822_partial_solve_wit_1 : P2822_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_P2822_partial_solve_wit_2 : P2822_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_12 : P2822_prepare_safety_wit_12 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_43 : P2822_prepare_safety_wit_43 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_48 : P2822_prepare_safety_wit_48 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_53 : P2822_prepare_safety_wit_53 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_58 : P2822_prepare_safety_wit_58 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_63 : P2822_prepare_safety_wit_63 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_82 : P2822_prepare_safety_wit_82 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_87 : P2822_prepare_safety_wit_87 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_92 : P2822_prepare_safety_wit_92 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_97 : P2822_prepare_safety_wit_97 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_102 : P2822_prepare_safety_wit_102 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_131 : P2822_prepare_safety_wit_131 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_138 : P2822_prepare_safety_wit_138 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_145 : P2822_prepare_safety_wit_145 (programVariables := programVariables)
  proof_of_P2822_prepare_safety_wit_152 : P2822_prepare_safety_wit_152 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_1 : P2822_prepare_entail_wit_1 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_2 : P2822_prepare_entail_wit_2 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_3_1 : P2822_prepare_entail_wit_3_1 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_3_2 : P2822_prepare_entail_wit_3_2 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_3_3 : P2822_prepare_entail_wit_3_3 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_3_4 : P2822_prepare_entail_wit_3_4 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_3_5 : P2822_prepare_entail_wit_3_5 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_3_6 : P2822_prepare_entail_wit_3_6 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_3_7 : P2822_prepare_entail_wit_3_7 (programVariables := programVariables)
  proof_of_P2822_prepare_entail_wit_4 : P2822_prepare_entail_wit_4 (programVariables := programVariables)
  proof_of_P2822_prepare_return_wit_1 : P2822_prepare_return_wit_1 (programVariables := programVariables)
  proof_of_P2822_query_return_wit_1 : P2822_query_return_wit_1 (programVariables := programVariables)
  proof_of_P2822_return_wit_1 : P2822_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_goal
