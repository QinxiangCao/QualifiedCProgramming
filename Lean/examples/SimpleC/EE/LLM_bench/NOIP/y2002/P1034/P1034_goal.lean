import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program
import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program_spec
import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program
open SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P1034_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def p1034_bound_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((0 : Int) <= len)) (PreH4 : (len <= n)) (PreH5 : ((0 : Int) <= group)) (PreH6 : (group < 4)) (PreH7 : ((0 : Int) <= lower)) (PreH8 : (lower <= 1)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_bound_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (501 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 501) ”

noncomputable def p1034_bound_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def p1034_bound_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_bound_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result" ) )) # Int |-> (501))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_bound_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result" ) )) # Int |-> ((-1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_bound_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i tags (0 : Int)) = group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= group)) (PreH10 : (group < 4)) (PreH11 : ((0 : Int) <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> ((0 : Int) <= result))) (PreH16 : ((lower = (0 : Int)) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** ((( &( "value" ) )) # Int |-> ((Znth i coords (0 : Int))))
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_bound_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) < result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> ((Znth i coords (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def p1034_bound_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) < result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> ((Znth i coords (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_bound_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) >= result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def p1034_bound_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) >= result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_bound_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result < (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> ((Znth i coords (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def p1034_bound_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result < (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> ((Znth i coords (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_bound_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result >= (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def p1034_bound_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result >= (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_bound_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i tags (0 : Int)) ≠ group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= group)) (PreH10 : (group < 4)) (PreH11 : ((0 : Int) <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> ((0 : Int) <= result))) (PreH16 : ((lower = (0 : Int)) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full a n coords)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def p1034_bound_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i tags (0 : Int)) ≠ group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= group)) (PreH10 : (group < 4)) (PreH11 : ((0 : Int) <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> ((0 : Int) <= result))) (PreH16 : ((lower = (0 : Int)) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full labels n tags)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full a n coords)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_bound_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= 501) ” &&
  “ (501 <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= 501)) ” &&
  “ ((lower = (0 : Int)) -> (501 <= 500)) ” &&
  “ (GroupBound coords tags (0 : Int) group lower 501) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)
) ∨
(
forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  TT && emp 
|--
  “ (GroupBound coords tags (0 : Int) group lower 501) ”
  &&  emp
)

noncomputable def p1034_bound_entail_wit_1_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (GroupBound coords tags (0 : Int) group lower 501)

noncomputable def p1034_bound_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= (-1))) ” &&
  “ ((lower = (0 : Int)) -> ((-1) <= 500)) ” &&
  “ (GroupBound coords tags (0 : Int) group lower (-1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)
) ∨
(
forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  TT && emp 
|--
  “ (GroupBound coords tags (0 : Int) group (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def p1034_bound_entail_wit_1_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) ,
forall (PreH1 : (lower = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= group)) (PreH7 : (group < 4)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= 1)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (GroupBound coords tags (0 : Int) group (0 : Int) (-1))

noncomputable def p1034_bound_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) < result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= (Znth i coords (0 : Int))) ” &&
  “ ((Znth i coords (0 : Int)) <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= (Znth i coords (0 : Int)))) ” &&
  “ ((lower = (0 : Int)) -> ((Znth i coords (0 : Int)) <= 500)) ” &&
  “ (GroupBound coords tags (i + 1) group lower (Znth i coords (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)
) ∨
(
forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) < result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1) group lower (Znth i coords (0 : Int))) ” &&
  “ ((lower = 1) -> ((0 : Int) <= (Znth i coords (0 : Int)))) ” &&
  “ ((-1) <= (Znth i coords (0 : Int))) ”
  &&  emp
)

noncomputable def p1034_bound_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) < result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (GroupBound coords tags (i + 1) group lower (Znth i coords (0 : Int)))

noncomputable def p1034_bound_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) < result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((lower = 1) -> ((0 : Int) <= (Znth i coords (0 : Int))))

noncomputable def p1034_bound_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) < result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((-1) <= (Znth i coords (0 : Int)))

noncomputable def p1034_bound_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) >= result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= result) ” &&
  “ (result <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= result)) ” &&
  “ ((lower = (0 : Int)) -> (result <= 500)) ” &&
  “ (GroupBound coords tags (i + 1) group lower result) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)
) ∨
(
forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) >= result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1) group lower result) ”
  &&  emp
)

noncomputable def p1034_bound_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i coords (0 : Int)) >= result)) (PreH2 : (lower ≠ (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (GroupBound coords tags (i + 1) group lower result)

noncomputable def p1034_bound_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result < (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= (Znth i coords (0 : Int))) ” &&
  “ ((Znth i coords (0 : Int)) <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= (Znth i coords (0 : Int)))) ” &&
  “ ((lower = (0 : Int)) -> ((Znth i coords (0 : Int)) <= 500)) ” &&
  “ (GroupBound coords tags (i + 1) group lower (Znth i coords (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)
) ∨
(
forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result < (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1) group (0 : Int) (Znth i coords (0 : Int))) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((Znth i coords (0 : Int)) <= 500)) ” &&
  “ ((Znth i coords (0 : Int)) <= 501) ”
  &&  emp
)

noncomputable def p1034_bound_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result < (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (GroupBound coords tags (i + 1) group (0 : Int) (Znth i coords (0 : Int)))

noncomputable def p1034_bound_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result < (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (((0 : Int) = (0 : Int)) -> ((Znth i coords (0 : Int)) <= 500))

noncomputable def p1034_bound_entail_wit_2_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result < (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  ((Znth i coords (0 : Int)) <= 501)

noncomputable def p1034_bound_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result >= (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= result) ” &&
  “ (result <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= result)) ” &&
  “ ((lower = (0 : Int)) -> (result <= 500)) ” &&
  “ (GroupBound coords tags (i + 1) group lower result) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)
) ∨
(
forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result >= (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1) group (0 : Int) result) ”
  &&  emp
)

noncomputable def p1034_bound_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result >= (Znth i coords (0 : Int)))) (PreH2 : (lower = (0 : Int))) (PreH3 : ((Znth i tags (0 : Int)) = group)) (PreH4 : (i < len)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= len)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group < 4)) (PreH13 : ((0 : Int) <= lower)) (PreH14 : (lower <= 1)) (PreH15 : ((-1) <= result)) (PreH16 : (result <= 501)) (PreH17 : ((lower = 1) -> ((0 : Int) <= result))) (PreH18 : ((lower = (0 : Int)) -> (result <= 500))) (PreH19 : (GroupBound coords tags i group lower result)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (GroupBound coords tags (i + 1) group (0 : Int) result)

noncomputable def p1034_bound_entail_wit_2_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i tags (0 : Int)) ≠ group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= group)) (PreH10 : (group < 4)) (PreH11 : ((0 : Int) <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> ((0 : Int) <= result))) (PreH16 : ((lower = (0 : Int)) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full labels n tags)
  ** (intArray.full a n coords)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= result) ” &&
  “ (result <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= result)) ” &&
  “ ((lower = (0 : Int)) -> (result <= 500)) ” &&
  “ (GroupBound coords tags (i + 1) group lower result) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)
) ∨
(
forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i tags (0 : Int)) ≠ group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= group)) (PreH10 : (group < 4)) (PreH11 : ((0 : Int) <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> ((0 : Int) <= result))) (PreH16 : ((lower = (0 : Int)) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  TT && emp 
|--
  “ (GroupBound coords tags (i + 1) group lower result) ”
  &&  emp
)

noncomputable def p1034_bound_entail_wit_2_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i tags (0 : Int)) ≠ group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= group)) (PreH10 : (group < 4)) (PreH11 : ((0 : Int) <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> ((0 : Int) <= result))) (PreH16 : ((lower = (0 : Int)) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (GroupBound coords tags (i + 1) group lower result)

noncomputable def p1034_bound_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= len)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group < 4)) (PreH10 : ((0 : Int) <= lower)) (PreH11 : (lower <= 1)) (PreH12 : ((-1) <= result)) (PreH13 : (result <= 501)) (PreH14 : ((lower = 1) -> ((0 : Int) <= result))) (PreH15 : ((lower = (0 : Int)) -> (result <= 500))) (PreH16 : (GroupBound coords tags i group lower result)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (GroupBound coords tags len group lower result) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)
) ∨
(
forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= len)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group < 4)) (PreH10 : ((0 : Int) <= lower)) (PreH11 : (lower <= 1)) (PreH12 : ((-1) <= result)) (PreH13 : (result <= 501)) (PreH14 : ((lower = 1) -> ((0 : Int) <= result))) (PreH15 : ((lower = (0 : Int)) -> (result <= 500))) (PreH16 : (GroupBound coords tags i group lower result)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  TT && emp 
|--
  “ (GroupBound coords tags len group lower result) ”
  &&  emp
)

noncomputable def p1034_bound_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= len)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group < 4)) (PreH10 : ((0 : Int) <= lower)) (PreH11 : (lower <= 1)) (PreH12 : ((-1) <= result)) (PreH13 : (result <= 501)) (PreH14 : ((lower = 1) -> ((0 : Int) <= result))) (PreH15 : ((lower = (0 : Int)) -> (result <= 500))) (PreH16 : (GroupBound coords tags i group lower result)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (GroupBound coords tags len group lower result)

noncomputable def p1034_bound_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < len)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= len)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group < 4)) (PreH10 : ((0 : Int) <= lower)) (PreH11 : (lower <= 1)) (PreH12 : ((-1) <= result)) (PreH13 : (result <= 501)) (PreH14 : ((lower = 1) -> ((0 : Int) <= result))) (PreH15 : ((lower = (0 : Int)) -> (result <= 500))) (PreH16 : (GroupBound coords tags i group lower result)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full a n coords)
  ** (intArray.full labels n tags)
|--
  “ (i < len) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= result) ” &&
  “ (result <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= result)) ” &&
  “ ((lower = (0 : Int)) -> (result <= 500)) ” &&
  “ (GroupBound coords tags i group lower result) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (((labels + (i * sizeof(INT)))) # Int |-> ((Znth i tags (0 : Int))))
  ** (intArray.missing_i labels i (0 : Int) n tags)
  ** (intArray.full a n coords)

noncomputable def p1034_bound_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (coords : (List Int)) (tags : (List Int)) (a : Int) (labels : Int) (n : Int) (len : Int) (group : Int) (lower : Int) (i : Int) (result : Int) ,
forall (PreH1 : ((Znth i tags (0 : Int)) = group)) (PreH2 : (i < len)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= group)) (PreH10 : (group < 4)) (PreH11 : ((0 : Int) <= lower)) (PreH12 : (lower <= 1)) (PreH13 : ((-1) <= result)) (PreH14 : (result <= 501)) (PreH15 : ((lower = 1) -> ((0 : Int) <= result))) (PreH16 : ((lower = (0 : Int)) -> (result <= 500))) (PreH17 : (GroupBound coords tags i group lower result)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) coords)) ,
  (intArray.full labels n tags)
  ** (intArray.full a n coords)
|--
  “ ((Znth i tags (0 : Int)) = group) ” &&
  “ (i < len) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= len) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((-1) <= result) ” &&
  “ (result <= 501) ” &&
  “ ((lower = 1) -> ((0 : Int) <= result)) ” &&
  “ ((lower = (0 : Int)) -> (result <= 500)) ” &&
  “ (GroupBound coords tags i group lower result) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i coords (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n coords)
  ** (intArray.full labels n tags)

noncomputable def p1034_evaluate_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((0 : Int) <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_evaluate_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((0 : Int) <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "g" ) )) # Int |->_)
  ** ((( &( "area" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_evaluate_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) ,
forall (PreH1 : (g < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g <= k)) (PreH10 : ((0 : Int) <= area)) (PreH11 : (area <= (250000 * g))) (PreH12 : (GroupsArea xs ys tags len g area)) (PreH13 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "lx" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) ,
forall (PreH1 : (GroupBound xs tags len g 1 retval)) (PreH2 : (g < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= g)) (PreH10 : (g <= k)) (PreH11 : ((0 : Int) <= area)) (PreH12 : (area <= (250000 * g))) (PreH13 : (GroupsArea xs ys tags len g area)) (PreH14 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "rx" ) )) # Int |->_)
  ** (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** ((( &( "lx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** (intArray.full y n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_evaluate_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH2 : (GroupBound xs tags len g 1 retval)) (PreH3 : (g < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((0 : Int) <= len)) (PreH7 : (len <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 4)) (PreH10 : ((0 : Int) <= g)) (PreH11 : (g <= k)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "ly" ) )) # Int |->_)
  ** (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** ((( &( "rx" ) )) # Int |-> (retval_2))
  ** ((( &( "lx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** (intArray.full y n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (GroupBound ys tags len g 1 retval_3)) (PreH2 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH3 : (GroupBound xs tags len g 1 retval)) (PreH4 : (g < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 4)) (PreH11 : ((0 : Int) <= g)) (PreH12 : (g <= k)) (PreH13 : ((0 : Int) <= area)) (PreH14 : (area <= (250000 * g))) (PreH15 : (GroupsArea xs ys tags len g area)) (PreH16 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "ty" ) )) # Int |->_)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "ly" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "rx" ) )) # Int |-> (retval_2))
  ** ((( &( "lx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> (area))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_evaluate_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "h" ) )) # Int |->_)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "ty" ) )) # Int |-> (retval_4))
  ** ((( &( "ly" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "rx" ) )) # Int |-> (retval_2))
  ** ((( &( "lx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> (area))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_evaluate_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h < g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "hlx" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) ,
forall (PreH1 : (GroupBound xs tags len h 1 retval)) (PreH2 : (h < g)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= g)) (PreH10 : (g < k)) (PreH11 : ((0 : Int) <= h)) (PreH12 : (h <= g)) (PreH13 : ((0 : Int) <= area)) (PreH14 : (area <= (250000 * g))) (PreH15 : (GroupsArea xs ys tags len g area)) (PreH16 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH17 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH18 : (GroupBound xs tags len g 1 lx)) (PreH19 : (GroupBound xs tags len g (0 : Int) rx)) (PreH20 : (GroupBound ys tags len g 1 ly)) (PreH21 : (GroupBound ys tags len g (0 : Int) ty)) (PreH22 : ((0 : Int) <= lx)) (PreH23 : (lx <= rx)) (PreH24 : (rx <= 500)) (PreH25 : ((0 : Int) <= ly)) (PreH26 : (ly <= 501)) (PreH27 : ((-1) <= ty)) (PreH28 : (ty <= 500)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "hrx" ) )) # Int |->_)
  ** (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full y n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_evaluate_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH2 : (GroupBound xs tags len h 1 retval)) (PreH3 : (h < g)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((0 : Int) <= len)) (PreH7 : (len <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 4)) (PreH10 : ((0 : Int) <= g)) (PreH11 : (g < k)) (PreH12 : ((0 : Int) <= h)) (PreH13 : (h <= g)) (PreH14 : ((0 : Int) <= area)) (PreH15 : (area <= (250000 * g))) (PreH16 : (GroupsArea xs ys tags len g area)) (PreH17 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH18 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH19 : (GroupBound xs tags len g 1 lx)) (PreH20 : (GroupBound xs tags len g (0 : Int) rx)) (PreH21 : (GroupBound ys tags len g 1 ly)) (PreH22 : (GroupBound ys tags len g (0 : Int) ty)) (PreH23 : ((0 : Int) <= lx)) (PreH24 : (lx <= rx)) (PreH25 : (rx <= 500)) (PreH26 : ((0 : Int) <= ly)) (PreH27 : (ly <= 501)) (PreH28 : ((-1) <= ty)) (PreH29 : (ty <= 500)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "hby" ) )) # Int |->_)
  ** (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full y n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (GroupBound ys tags len h 1 retval_3)) (PreH2 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH3 : (GroupBound xs tags len h 1 retval)) (PreH4 : (h < g)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 4)) (PreH11 : ((0 : Int) <= g)) (PreH12 : (g < k)) (PreH13 : ((0 : Int) <= h)) (PreH14 : (h <= g)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH20 : (GroupBound xs tags len g 1 lx)) (PreH21 : (GroupBound xs tags len g (0 : Int) rx)) (PreH22 : (GroupBound ys tags len g 1 ly)) (PreH23 : (GroupBound ys tags len g (0 : Int) ty)) (PreH24 : ((0 : Int) <= lx)) (PreH25 : (lx <= rx)) (PreH26 : (rx <= 500)) (PreH27 : ((0 : Int) <= ly)) (PreH28 : (ly <= 501)) (PreH29 : ((-1) <= ty)) (PreH30 : (ty <= 500)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "hty" ) )) # Int |->_)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_evaluate_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 <= ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ (250001 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 250001) ”

noncomputable def p1034_evaluate_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH6 : (GroupBound ys tags len h 1 retval_3)) (PreH7 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH8 : (GroupBound xs tags len h 1 retval)) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : ((0 : Int) <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : ((0 : Int) <= g)) (PreH17 : (g < k)) (PreH18 : ((0 : Int) <= h)) (PreH19 : (h <= g)) (PreH20 : ((0 : Int) <= area)) (PreH21 : (area <= (250000 * g))) (PreH22 : (GroupsArea xs ys tags len g area)) (PreH23 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH24 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH25 : (GroupBound xs tags len g 1 lx)) (PreH26 : (GroupBound xs tags len g (0 : Int) rx)) (PreH27 : (GroupBound ys tags len g 1 ly)) (PreH28 : (GroupBound ys tags len g (0 : Int) ty)) (PreH29 : ((0 : Int) <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : ((0 : Int) <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ ((h + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h + 1)) ”

noncomputable def p1034_evaluate_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH6 : (GroupBound ys tags len h 1 retval_3)) (PreH7 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH8 : (GroupBound xs tags len h 1 retval)) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : ((0 : Int) <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : ((0 : Int) <= g)) (PreH17 : (g < k)) (PreH18 : ((0 : Int) <= h)) (PreH19 : (h <= g)) (PreH20 : ((0 : Int) <= area)) (PreH21 : (area <= (250000 * g))) (PreH22 : (GroupsArea xs ys tags len g area)) (PreH23 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH24 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH25 : (GroupBound xs tags len g 1 lx)) (PreH26 : (GroupBound xs tags len g (0 : Int) rx)) (PreH27 : (GroupBound ys tags len g 1 ly)) (PreH28 : (GroupBound ys tags len g (0 : Int) ty)) (PreH29 : ((0 : Int) <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : ((0 : Int) <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH4 : (GroupBound ys tags len h 1 retval_3)) (PreH5 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH6 : (GroupBound xs tags len h 1 retval)) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : ((0 : Int) <= g)) (PreH15 : (g < k)) (PreH16 : ((0 : Int) <= h)) (PreH17 : (h <= g)) (PreH18 : ((0 : Int) <= area)) (PreH19 : (area <= (250000 * g))) (PreH20 : (GroupsArea xs ys tags len g area)) (PreH21 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH22 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH23 : (GroupBound xs tags len g 1 lx)) (PreH24 : (GroupBound xs tags len g (0 : Int) rx)) (PreH25 : (GroupBound ys tags len g 1 ly)) (PreH26 : (GroupBound ys tags len g (0 : Int) ty)) (PreH27 : ((0 : Int) <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : ((0 : Int) <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ ((h + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h + 1)) ”

noncomputable def p1034_evaluate_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH4 : (GroupBound ys tags len h 1 retval_3)) (PreH5 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH6 : (GroupBound xs tags len h 1 retval)) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : ((0 : Int) <= g)) (PreH15 : (g < k)) (PreH16 : ((0 : Int) <= h)) (PreH17 : (h <= g)) (PreH18 : ((0 : Int) <= area)) (PreH19 : (area <= (250000 * g))) (PreH20 : (GroupsArea xs ys tags len g area)) (PreH21 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH22 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH23 : (GroupBound xs tags len g 1 lx)) (PreH24 : (GroupBound xs tags len g (0 : Int) rx)) (PreH25 : (GroupBound ys tags len g 1 ly)) (PreH26 : (GroupBound ys tags len g (0 : Int) ty)) (PreH27 : ((0 : Int) <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : ((0 : Int) <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len h 1 retval_3)) (PreH4 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len h 1 retval)) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g < k)) (PreH15 : ((0 : Int) <= h)) (PreH16 : (h <= g)) (PreH17 : ((0 : Int) <= area)) (PreH18 : (area <= (250000 * g))) (PreH19 : (GroupsArea xs ys tags len g area)) (PreH20 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH21 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH22 : (GroupBound xs tags len g 1 lx)) (PreH23 : (GroupBound xs tags len g (0 : Int) rx)) (PreH24 : (GroupBound ys tags len g 1 ly)) (PreH25 : (GroupBound ys tags len g (0 : Int) ty)) (PreH26 : ((0 : Int) <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : ((0 : Int) <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ ((h + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h + 1)) ”

noncomputable def p1034_evaluate_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len h 1 retval_3)) (PreH4 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len h 1 retval)) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g < k)) (PreH15 : ((0 : Int) <= h)) (PreH16 : (h <= g)) (PreH17 : ((0 : Int) <= area)) (PreH18 : (area <= (250000 * g))) (PreH19 : (GroupsArea xs ys tags len g area)) (PreH20 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH21 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH22 : (GroupBound xs tags len g 1 lx)) (PreH23 : (GroupBound xs tags len g (0 : Int) rx)) (PreH24 : (GroupBound ys tags len g 1 ly)) (PreH25 : (GroupBound ys tags len g (0 : Int) ty)) (PreH26 : ((0 : Int) <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : ((0 : Int) <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH5 : (GroupBound ys tags len h 1 retval_3)) (PreH6 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH7 : (GroupBound xs tags len h 1 retval)) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : ((0 : Int) <= g)) (PreH16 : (g < k)) (PreH17 : ((0 : Int) <= h)) (PreH18 : (h <= g)) (PreH19 : ((0 : Int) <= area)) (PreH20 : (area <= (250000 * g))) (PreH21 : (GroupsArea xs ys tags len g area)) (PreH22 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH23 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH24 : (GroupBound xs tags len g 1 lx)) (PreH25 : (GroupBound xs tags len g (0 : Int) rx)) (PreH26 : (GroupBound ys tags len g 1 ly)) (PreH27 : (GroupBound ys tags len g (0 : Int) ty)) (PreH28 : ((0 : Int) <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : ((0 : Int) <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ ((h + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h + 1)) ”

noncomputable def p1034_evaluate_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH5 : (GroupBound ys tags len h 1 retval_3)) (PreH6 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH7 : (GroupBound xs tags len h 1 retval)) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : ((0 : Int) <= g)) (PreH16 : (g < k)) (PreH17 : ((0 : Int) <= h)) (PreH18 : (h <= g)) (PreH19 : ((0 : Int) <= area)) (PreH20 : (area <= (250000 * g))) (PreH21 : (GroupsArea xs ys tags len g area)) (PreH22 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH23 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH24 : (GroupBound xs tags len g 1 lx)) (PreH25 : (GroupBound xs tags len g (0 : Int) rx)) (PreH26 : (GroupBound ys tags len g 1 ly)) (PreH27 : (GroupBound ys tags len g (0 : Int) ty)) (PreH28 : ((0 : Int) <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : ((0 : Int) <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ ((h + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h + 1)) ”

noncomputable def p1034_evaluate_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "hty" ) )) # Int |-> (retval_4))
  ** ((( &( "hby" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "hrx" ) )) # Int |-> (retval_2))
  ** ((( &( "hlx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((area + ((rx - lx) * (ty - ly))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (area + ((rx - lx) * (ty - ly)))) ”

noncomputable def p1034_evaluate_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (((rx - lx) * (ty - ly)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((rx - lx) * (ty - ly))) ”

noncomputable def p1034_evaluate_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((ty - ly) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ty - ly)) ”

noncomputable def p1034_evaluate_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "area" ) )) # Int |-> (area))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((rx - lx) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rx - lx)) ”

noncomputable def p1034_evaluate_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> ((area + ((rx - lx) * (ty - ly)))))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((g + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (g + 1)) ”

noncomputable def p1034_evaluate_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> ((area + ((rx - lx) * (ty - ly)))))
  ** ((( &( "lx" ) )) # Int |-> (lx))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ly" ) )) # Int |-> (ly))
  ** ((( &( "ty" ) )) # Int |-> (ty))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "ty" ) )) # Int |-> (retval_4))
  ** ((( &( "ly" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "rx" ) )) # Int |-> (retval_2))
  ** ((( &( "lx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> (area))
|--
  “ ((g + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (g + 1)) ”

noncomputable def p1034_evaluate_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** ((( &( "ty" ) )) # Int |-> (retval_4))
  ** ((( &( "ly" ) )) # Int |-> (retval_3))
  ** (intArray.full x n xs)
  ** ((( &( "rx" ) )) # Int |-> (retval_2))
  ** ((( &( "lx" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "g" ) )) # Int |-> (g))
  ** ((( &( "area" ) )) # Int |-> (area))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_evaluate_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((0 : Int) <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (250000 * (0 : Int))) ” &&
  “ (GroupsArea xs ys tags len (0 : Int) (0 : Int)) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (0 : Int))) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((0 : Int) <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (0 : Int))) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ (GroupsArea xs ys tags len (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((0 : Int) <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (0 : Int))) -> (GroupSeparated xs ys tags len u v))

noncomputable def p1034_evaluate_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((0 : Int) <= len)) (PreH4 : (len <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 4)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (GroupsArea xs ys tags len (0 : Int) (0 : Int))

noncomputable def p1034_evaluate_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (0 : Int))) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 retval) ” &&
  “ (GroupBound xs tags len g (0 : Int) retval_2) ” &&
  “ (GroupBound ys tags len g 1 retval_3) ” &&
  “ (GroupBound ys tags len g (0 : Int) retval_4) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= retval_2) ” &&
  “ (retval_2 <= 500) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 501) ” &&
  “ ((-1) <= retval_4) ” &&
  “ (retval_4 <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ (retval_4 <= 500) ” &&
  “ ((-1) <= retval_4) ” &&
  “ (retval_3 <= 501) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_2 <= 500) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (0 : Int))) -> (GroupSeparated xs ys tags len g v)) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (retval_4 <= 500)

noncomputable def p1034_evaluate_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((-1) <= retval_4)

noncomputable def p1034_evaluate_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (retval_3 <= 501)

noncomputable def p1034_evaluate_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((0 : Int) <= retval_3)

noncomputable def p1034_evaluate_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (retval_2 <= 500)

noncomputable def p1034_evaluate_entail_wit_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((0 : Int) <= retval)

noncomputable def p1034_evaluate_entail_wit_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (v : Int), ((((0 : Int) <= v) ∧ (v < (0 : Int))) -> (GroupSeparated xs ys tags len g v))

noncomputable def p1034_evaluate_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH6 : (GroupBound ys tags len h 1 retval_3)) (PreH7 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH8 : (GroupBound xs tags len h 1 retval)) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : ((0 : Int) <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : ((0 : Int) <= g)) (PreH17 : (g < k)) (PreH18 : ((0 : Int) <= h)) (PreH19 : (h <= g)) (PreH20 : ((0 : Int) <= area)) (PreH21 : (area <= (250000 * g))) (PreH22 : (GroupsArea xs ys tags len g area)) (PreH23 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH24 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH25 : (GroupBound xs tags len g 1 lx)) (PreH26 : (GroupBound xs tags len g (0 : Int) rx)) (PreH27 : (GroupBound ys tags len g 1 ly)) (PreH28 : (GroupBound ys tags len g (0 : Int) ty)) (PreH29 : ((0 : Int) <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : ((0 : Int) <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= (h + 1)) ” &&
  “ ((h + 1) <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH6 : (GroupBound ys tags len h 1 retval_3)) (PreH7 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH8 : (GroupBound xs tags len h 1 retval)) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : ((0 : Int) <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : ((0 : Int) <= g)) (PreH17 : (g < k)) (PreH18 : ((0 : Int) <= h)) (PreH19 : (h <= g)) (PreH20 : ((0 : Int) <= area)) (PreH21 : (area <= (250000 * g))) (PreH22 : (GroupsArea xs ys tags len g area)) (PreH23 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH24 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH25 : (GroupBound xs tags len g 1 lx)) (PreH26 : (GroupBound xs tags len g (0 : Int) rx)) (PreH27 : (GroupBound ys tags len g 1 ly)) (PreH28 : (GroupBound ys tags len g (0 : Int) ty)) (PreH29 : ((0 : Int) <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : ((0 : Int) <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (ly > retval_4)) (PreH2 : (retval <= rx)) (PreH3 : (lx <= retval_2)) (PreH4 : (retval <= retval_2)) (PreH5 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH6 : (GroupBound ys tags len h 1 retval_3)) (PreH7 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH8 : (GroupBound xs tags len h 1 retval)) (PreH9 : (h < g)) (PreH10 : (1 <= n)) (PreH11 : (n <= 50)) (PreH12 : ((0 : Int) <= len)) (PreH13 : (len <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 4)) (PreH16 : ((0 : Int) <= g)) (PreH17 : (g < k)) (PreH18 : ((0 : Int) <= h)) (PreH19 : (h <= g)) (PreH20 : ((0 : Int) <= area)) (PreH21 : (area <= (250000 * g))) (PreH22 : (GroupsArea xs ys tags len g area)) (PreH23 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH24 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH25 : (GroupBound xs tags len g 1 lx)) (PreH26 : (GroupBound xs tags len g (0 : Int) rx)) (PreH27 : (GroupBound ys tags len g 1 ly)) (PreH28 : (GroupBound ys tags len g (0 : Int) ty)) (PreH29 : ((0 : Int) <= lx)) (PreH30 : (lx <= rx)) (PreH31 : (rx <= 500)) (PreH32 : ((0 : Int) <= ly)) (PreH33 : (ly <= 501)) (PreH34 : ((-1) <= ty)) (PreH35 : (ty <= 500)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v))

noncomputable def p1034_evaluate_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH4 : (GroupBound ys tags len h 1 retval_3)) (PreH5 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH6 : (GroupBound xs tags len h 1 retval)) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : ((0 : Int) <= g)) (PreH15 : (g < k)) (PreH16 : ((0 : Int) <= h)) (PreH17 : (h <= g)) (PreH18 : ((0 : Int) <= area)) (PreH19 : (area <= (250000 * g))) (PreH20 : (GroupsArea xs ys tags len g area)) (PreH21 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH22 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH23 : (GroupBound xs tags len g 1 lx)) (PreH24 : (GroupBound xs tags len g (0 : Int) rx)) (PreH25 : (GroupBound ys tags len g 1 ly)) (PreH26 : (GroupBound ys tags len g (0 : Int) ty)) (PreH27 : ((0 : Int) <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : ((0 : Int) <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= (h + 1)) ” &&
  “ ((h + 1) <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH4 : (GroupBound ys tags len h 1 retval_3)) (PreH5 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH6 : (GroupBound xs tags len h 1 retval)) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : ((0 : Int) <= g)) (PreH15 : (g < k)) (PreH16 : ((0 : Int) <= h)) (PreH17 : (h <= g)) (PreH18 : ((0 : Int) <= area)) (PreH19 : (area <= (250000 * g))) (PreH20 : (GroupsArea xs ys tags len g area)) (PreH21 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH22 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH23 : (GroupBound xs tags len g 1 lx)) (PreH24 : (GroupBound xs tags len g (0 : Int) rx)) (PreH25 : (GroupBound ys tags len g 1 ly)) (PreH26 : (GroupBound ys tags len g (0 : Int) ty)) (PreH27 : ((0 : Int) <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : ((0 : Int) <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (lx > retval_2)) (PreH2 : (retval <= retval_2)) (PreH3 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH4 : (GroupBound ys tags len h 1 retval_3)) (PreH5 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH6 : (GroupBound xs tags len h 1 retval)) (PreH7 : (h < g)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 4)) (PreH14 : ((0 : Int) <= g)) (PreH15 : (g < k)) (PreH16 : ((0 : Int) <= h)) (PreH17 : (h <= g)) (PreH18 : ((0 : Int) <= area)) (PreH19 : (area <= (250000 * g))) (PreH20 : (GroupsArea xs ys tags len g area)) (PreH21 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH22 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH23 : (GroupBound xs tags len g 1 lx)) (PreH24 : (GroupBound xs tags len g (0 : Int) rx)) (PreH25 : (GroupBound ys tags len g 1 ly)) (PreH26 : (GroupBound ys tags len g (0 : Int) ty)) (PreH27 : ((0 : Int) <= lx)) (PreH28 : (lx <= rx)) (PreH29 : (rx <= 500)) (PreH30 : ((0 : Int) <= ly)) (PreH31 : (ly <= 501)) (PreH32 : ((-1) <= ty)) (PreH33 : (ty <= 500)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v))

noncomputable def p1034_evaluate_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len h 1 retval_3)) (PreH4 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len h 1 retval)) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g < k)) (PreH15 : ((0 : Int) <= h)) (PreH16 : (h <= g)) (PreH17 : ((0 : Int) <= area)) (PreH18 : (area <= (250000 * g))) (PreH19 : (GroupsArea xs ys tags len g area)) (PreH20 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH21 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH22 : (GroupBound xs tags len g 1 lx)) (PreH23 : (GroupBound xs tags len g (0 : Int) rx)) (PreH24 : (GroupBound ys tags len g 1 ly)) (PreH25 : (GroupBound ys tags len g (0 : Int) ty)) (PreH26 : ((0 : Int) <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : ((0 : Int) <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= (h + 1)) ” &&
  “ ((h + 1) <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len h 1 retval_3)) (PreH4 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len h 1 retval)) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g < k)) (PreH15 : ((0 : Int) <= h)) (PreH16 : (h <= g)) (PreH17 : ((0 : Int) <= area)) (PreH18 : (area <= (250000 * g))) (PreH19 : (GroupsArea xs ys tags len g area)) (PreH20 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH21 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH22 : (GroupBound xs tags len g 1 lx)) (PreH23 : (GroupBound xs tags len g (0 : Int) rx)) (PreH24 : (GroupBound ys tags len g 1 ly)) (PreH25 : (GroupBound ys tags len g (0 : Int) ty)) (PreH26 : ((0 : Int) <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : ((0 : Int) <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len h 1 retval_3)) (PreH4 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len h 1 retval)) (PreH6 : (h < g)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g < k)) (PreH15 : ((0 : Int) <= h)) (PreH16 : (h <= g)) (PreH17 : ((0 : Int) <= area)) (PreH18 : (area <= (250000 * g))) (PreH19 : (GroupsArea xs ys tags len g area)) (PreH20 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH21 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH22 : (GroupBound xs tags len g 1 lx)) (PreH23 : (GroupBound xs tags len g (0 : Int) rx)) (PreH24 : (GroupBound ys tags len g 1 ly)) (PreH25 : (GroupBound ys tags len g (0 : Int) ty)) (PreH26 : ((0 : Int) <= lx)) (PreH27 : (lx <= rx)) (PreH28 : (rx <= 500)) (PreH29 : ((0 : Int) <= ly)) (PreH30 : (ly <= 501)) (PreH31 : ((-1) <= ty)) (PreH32 : (ty <= 500)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v))

noncomputable def p1034_evaluate_entail_wit_3_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH5 : (GroupBound ys tags len h 1 retval_3)) (PreH6 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH7 : (GroupBound xs tags len h 1 retval)) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : ((0 : Int) <= g)) (PreH16 : (g < k)) (PreH17 : ((0 : Int) <= h)) (PreH18 : (h <= g)) (PreH19 : ((0 : Int) <= area)) (PreH20 : (area <= (250000 * g))) (PreH21 : (GroupsArea xs ys tags len g area)) (PreH22 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH23 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH24 : (GroupBound xs tags len g 1 lx)) (PreH25 : (GroupBound xs tags len g (0 : Int) rx)) (PreH26 : (GroupBound ys tags len g 1 ly)) (PreH27 : (GroupBound ys tags len g (0 : Int) ty)) (PreH28 : ((0 : Int) <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : ((0 : Int) <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= (h + 1)) ” &&
  “ ((h + 1) <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH5 : (GroupBound ys tags len h 1 retval_3)) (PreH6 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH7 : (GroupBound xs tags len h 1 retval)) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : ((0 : Int) <= g)) (PreH16 : (g < k)) (PreH17 : ((0 : Int) <= h)) (PreH18 : (h <= g)) (PreH19 : ((0 : Int) <= area)) (PreH20 : (area <= (250000 * g))) (PreH21 : (GroupsArea xs ys tags len g area)) (PreH22 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH23 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH24 : (GroupBound xs tags len g 1 lx)) (PreH25 : (GroupBound xs tags len g (0 : Int) rx)) (PreH26 : (GroupBound ys tags len g 1 ly)) (PreH27 : (GroupBound ys tags len g (0 : Int) ty)) (PreH28 : ((0 : Int) <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : ((0 : Int) <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_3_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > rx)) (PreH2 : (lx <= retval_2)) (PreH3 : (retval <= retval_2)) (PreH4 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH5 : (GroupBound ys tags len h 1 retval_3)) (PreH6 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH7 : (GroupBound xs tags len h 1 retval)) (PreH8 : (h < g)) (PreH9 : (1 <= n)) (PreH10 : (n <= 50)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 4)) (PreH15 : ((0 : Int) <= g)) (PreH16 : (g < k)) (PreH17 : ((0 : Int) <= h)) (PreH18 : (h <= g)) (PreH19 : ((0 : Int) <= area)) (PreH20 : (area <= (250000 * g))) (PreH21 : (GroupsArea xs ys tags len g area)) (PreH22 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH23 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH24 : (GroupBound xs tags len g 1 lx)) (PreH25 : (GroupBound xs tags len g (0 : Int) rx)) (PreH26 : (GroupBound ys tags len g 1 ly)) (PreH27 : (GroupBound ys tags len g (0 : Int) ty)) (PreH28 : ((0 : Int) <= lx)) (PreH29 : (lx <= rx)) (PreH30 : (rx <= 500)) (PreH31 : ((0 : Int) <= ly)) (PreH32 : (ly <= 501)) (PreH33 : ((-1) <= ty)) (PreH34 : (ty <= 500)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v))

noncomputable def p1034_evaluate_entail_wit_3_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= (h + 1)) ” &&
  “ ((h + 1) <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v)) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_3_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 > ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (v : Int), ((((0 : Int) <= v) ∧ (v < (h + 1))) -> (GroupSeparated xs ys tags len g v))

noncomputable def p1034_evaluate_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= (g + 1)) ” &&
  “ ((g + 1) <= k) ” &&
  “ ((0 : Int) <= (area + ((rx - lx) * (ty - ly)))) ” &&
  “ ((area + ((rx - lx) * (ty - ly))) <= (250000 * (g + 1))) ” &&
  “ (GroupsArea xs ys tags len (g + 1) (area + ((rx - lx) * (ty - ly)))) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (g + 1))) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (g + 1))) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ (GroupsArea xs ys tags len (g + 1) (area + ((rx - lx) * (ty - ly)))) ” &&
  “ ((area + ((rx - lx) * (ty - ly))) <= (250000 * (g + 1))) ” &&
  “ ((0 : Int) <= (area + ((rx - lx) * (ty - ly)))) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (g + 1))) -> (GroupSeparated xs ys tags len u v))

noncomputable def p1034_evaluate_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (GroupsArea xs ys tags len (g + 1) (area + ((rx - lx) * (ty - ly))))

noncomputable def p1034_evaluate_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((area + ((rx - lx) * (ty - ly))) <= (250000 * (g + 1)))

noncomputable def p1034_evaluate_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h >= g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((0 : Int) <= (area + ((rx - lx) * (ty - ly))))

noncomputable def p1034_evaluate_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= (g + 1)) ” &&
  “ ((g + 1) <= k) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * (g + 1))) ” &&
  “ (GroupsArea xs ys tags len (g + 1) area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (g + 1))) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (g + 1))) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ (GroupsArea xs ys tags len (g + 1) area) ”
  &&  emp
)

noncomputable def p1034_evaluate_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < (g + 1))) -> (GroupSeparated xs ys tags len u v))

noncomputable def p1034_evaluate_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (GroupBound ys tags len g (0 : Int) retval_4)) (PreH3 : (GroupBound ys tags len g 1 retval_3)) (PreH4 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH5 : (GroupBound xs tags len g 1 retval)) (PreH6 : (g < k)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 4)) (PreH13 : ((0 : Int) <= g)) (PreH14 : (g <= k)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (GroupsArea xs ys tags len (g + 1) area)

noncomputable def p1034_evaluate_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) ,
forall (PreH1 : (g >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g <= k)) (PreH10 : ((0 : Int) <= area)) (PreH11 : (area <= (250000 * g))) (PreH12 : (GroupsArea xs ys tags len g area)) (PreH13 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (AssignmentEvaluation xs ys tags len k area) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) ,
forall (PreH1 : (g >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g <= k)) (PreH10 : ((0 : Int) <= area)) (PreH11 : (area <= (250000 * g))) (PreH12 : (GroupsArea xs ys tags len g area)) (PreH13 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ (AssignmentEvaluation xs ys tags len k area) ”
  &&  emp
)

noncomputable def p1034_evaluate_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) ,
forall (PreH1 : (g >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g <= k)) (PreH10 : ((0 : Int) <= area)) (PreH11 : (area <= (250000 * g))) (PreH12 : (GroupsArea xs ys tags len g area)) (PreH13 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (AssignmentEvaluation xs ys tags len k area)

noncomputable def p1034_evaluate_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 <= ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (AssignmentEvaluation xs ys tags len k 250001) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 <= ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ (AssignmentEvaluation xs ys tags len k 250001) ”
  &&  emp
)

noncomputable def p1034_evaluate_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_3 <= ty)) (PreH2 : (ly <= retval_4)) (PreH3 : (retval <= rx)) (PreH4 : (lx <= retval_2)) (PreH5 : (retval <= retval_2)) (PreH6 : (GroupBound ys tags len h (0 : Int) retval_4)) (PreH7 : (GroupBound ys tags len h 1 retval_3)) (PreH8 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH9 : (GroupBound xs tags len h 1 retval)) (PreH10 : (h < g)) (PreH11 : (1 <= n)) (PreH12 : (n <= 50)) (PreH13 : ((0 : Int) <= len)) (PreH14 : (len <= n)) (PreH15 : (1 <= k)) (PreH16 : (k <= 4)) (PreH17 : ((0 : Int) <= g)) (PreH18 : (g < k)) (PreH19 : ((0 : Int) <= h)) (PreH20 : (h <= g)) (PreH21 : ((0 : Int) <= area)) (PreH22 : (area <= (250000 * g))) (PreH23 : (GroupsArea xs ys tags len g area)) (PreH24 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH25 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH26 : (GroupBound xs tags len g 1 lx)) (PreH27 : (GroupBound xs tags len g (0 : Int) rx)) (PreH28 : (GroupBound ys tags len g 1 ly)) (PreH29 : (GroupBound ys tags len g (0 : Int) ty)) (PreH30 : ((0 : Int) <= lx)) (PreH31 : (lx <= rx)) (PreH32 : (rx <= 500)) (PreH33 : ((0 : Int) <= ly)) (PreH34 : (ly <= 501)) (PreH35 : ((-1) <= ty)) (PreH36 : (ty <= 500)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (AssignmentEvaluation xs ys tags len k 250001)

noncomputable def p1034_evaluate_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) ,
forall (PreH1 : (g < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g <= k)) (PreH10 : ((0 : Int) <= area)) (PreH11 : (area <= (250000 * g))) (PreH12 : (GroupsArea xs ys tags len g area)) (PreH13 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < 4) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ (g < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g <= k) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** (intArray.full y n ys)

noncomputable def p1034_evaluate_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) ,
forall (PreH1 : (GroupBound xs tags len g 1 retval)) (PreH2 : (g < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= g)) (PreH10 : (g <= k)) (PreH11 : ((0 : Int) <= area)) (PreH12 : (area <= (250000 * g))) (PreH13 : (GroupsArea xs ys tags len g area)) (PreH14 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** (intArray.full y n ys)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < 4) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ (GroupBound xs tags len g 1 retval) ” &&
  “ (g < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g <= k) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** (intArray.full y n ys)

noncomputable def p1034_evaluate_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH2 : (GroupBound xs tags len g 1 retval)) (PreH3 : (g < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((0 : Int) <= len)) (PreH7 : (len <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 4)) (PreH10 : ((0 : Int) <= g)) (PreH11 : (g <= k)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** (intArray.full y n ys)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < 4) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ (GroupBound xs tags len g (0 : Int) retval_2) ” &&
  “ (GroupBound xs tags len g 1 retval) ” &&
  “ (g < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g <= k) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)

noncomputable def p1034_evaluate_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (area : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (GroupBound ys tags len g 1 retval_3)) (PreH2 : (GroupBound xs tags len g (0 : Int) retval_2)) (PreH3 : (GroupBound xs tags len g 1 retval)) (PreH4 : (g < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 4)) (PreH11 : ((0 : Int) <= g)) (PreH12 : (g <= k)) (PreH13 : ((0 : Int) <= area)) (PreH14 : (area <= (250000 * g))) (PreH15 : (GroupsArea xs ys tags len g area)) (PreH16 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < 4) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ (GroupBound ys tags len g 1 retval_3) ” &&
  “ (GroupBound xs tags len g (0 : Int) retval_2) ” &&
  “ (GroupBound xs tags len g 1 retval) ” &&
  “ (g < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g <= k) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)

noncomputable def p1034_evaluate_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) ,
forall (PreH1 : (h < g)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((0 : Int) <= len)) (PreH5 : (len <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= g)) (PreH9 : (g < k)) (PreH10 : ((0 : Int) <= h)) (PreH11 : (h <= g)) (PreH12 : ((0 : Int) <= area)) (PreH13 : (area <= (250000 * g))) (PreH14 : (GroupsArea xs ys tags len g area)) (PreH15 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH16 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH17 : (GroupBound xs tags len g 1 lx)) (PreH18 : (GroupBound xs tags len g (0 : Int) rx)) (PreH19 : (GroupBound ys tags len g 1 ly)) (PreH20 : (GroupBound ys tags len g (0 : Int) ty)) (PreH21 : ((0 : Int) <= lx)) (PreH22 : (lx <= rx)) (PreH23 : (rx <= 500)) (PreH24 : ((0 : Int) <= ly)) (PreH25 : (ly <= 501)) (PreH26 : ((-1) <= ty)) (PreH27 : (ty <= 500)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= h) ” &&
  “ (h < 4) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ (h < g) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= h) ” &&
  “ (h <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** (intArray.full y n ys)

noncomputable def p1034_evaluate_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) ,
forall (PreH1 : (GroupBound xs tags len h 1 retval)) (PreH2 : (h < g)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= g)) (PreH10 : (g < k)) (PreH11 : ((0 : Int) <= h)) (PreH12 : (h <= g)) (PreH13 : ((0 : Int) <= area)) (PreH14 : (area <= (250000 * g))) (PreH15 : (GroupsArea xs ys tags len g area)) (PreH16 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH17 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH18 : (GroupBound xs tags len g 1 lx)) (PreH19 : (GroupBound xs tags len g (0 : Int) rx)) (PreH20 : (GroupBound ys tags len g 1 ly)) (PreH21 : (GroupBound ys tags len g (0 : Int) ty)) (PreH22 : ((0 : Int) <= lx)) (PreH23 : (lx <= rx)) (PreH24 : (rx <= 500)) (PreH25 : ((0 : Int) <= ly)) (PreH26 : (ly <= 501)) (PreH27 : ((-1) <= ty)) (PreH28 : (ty <= 500)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** (intArray.full y n ys)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= h) ” &&
  “ (h < 4) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ (GroupBound xs tags len h 1 retval) ” &&
  “ (h < g) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= h) ” &&
  “ (h <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** (intArray.full y n ys)

noncomputable def p1034_evaluate_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH2 : (GroupBound xs tags len h 1 retval)) (PreH3 : (h < g)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((0 : Int) <= len)) (PreH7 : (len <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 4)) (PreH10 : ((0 : Int) <= g)) (PreH11 : (g < k)) (PreH12 : ((0 : Int) <= h)) (PreH13 : (h <= g)) (PreH14 : ((0 : Int) <= area)) (PreH15 : (area <= (250000 * g))) (PreH16 : (GroupsArea xs ys tags len g area)) (PreH17 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH18 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH19 : (GroupBound xs tags len g 1 lx)) (PreH20 : (GroupBound xs tags len g (0 : Int) rx)) (PreH21 : (GroupBound ys tags len g 1 ly)) (PreH22 : (GroupBound ys tags len g (0 : Int) ty)) (PreH23 : ((0 : Int) <= lx)) (PreH24 : (lx <= rx)) (PreH25 : (rx <= 500)) (PreH26 : ((0 : Int) <= ly)) (PreH27 : (ly <= 501)) (PreH28 : ((-1) <= ty)) (PreH29 : (ty <= 500)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full labels n tags)
  ** (intArray.full y n ys)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= h) ” &&
  “ (h < 4) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ (GroupBound xs tags len h (0 : Int) retval_2) ” &&
  “ (GroupBound xs tags len h 1 retval) ” &&
  “ (h < g) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= h) ” &&
  “ (h <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)

noncomputable def p1034_evaluate_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (len : Int) (k : Int) (g : Int) (h : Int) (area : Int) (lx : Int) (rx : Int) (ly : Int) (ty : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (GroupBound ys tags len h 1 retval_3)) (PreH2 : (GroupBound xs tags len h (0 : Int) retval_2)) (PreH3 : (GroupBound xs tags len h 1 retval)) (PreH4 : (h < g)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 4)) (PreH11 : ((0 : Int) <= g)) (PreH12 : (g < k)) (PreH13 : ((0 : Int) <= h)) (PreH14 : (h <= g)) (PreH15 : ((0 : Int) <= area)) (PreH16 : (area <= (250000 * g))) (PreH17 : (GroupsArea xs ys tags len g area)) (PreH18 : forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v))) (PreH19 : forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v))) (PreH20 : (GroupBound xs tags len g 1 lx)) (PreH21 : (GroupBound xs tags len g (0 : Int) rx)) (PreH22 : (GroupBound ys tags len g 1 ly)) (PreH23 : (GroupBound ys tags len g (0 : Int) ty)) (PreH24 : ((0 : Int) <= lx)) (PreH25 : (lx <= rx)) (PreH26 : (rx <= 500)) (PreH27 : ((0 : Int) <= ly)) (PreH28 : (ly <= 501)) (PreH29 : ((-1) <= ty)) (PreH30 : (ty <= 500)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= h) ” &&
  “ (h < 4) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ (GroupBound ys tags len h 1 retval_3) ” &&
  “ (GroupBound xs tags len h (0 : Int) retval_2) ” &&
  “ (GroupBound xs tags len h 1 retval) ” &&
  “ (h < g) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= g) ” &&
  “ (g < k) ” &&
  “ ((0 : Int) <= h) ” &&
  “ (h <= g) ” &&
  “ ((0 : Int) <= area) ” &&
  “ (area <= (250000 * g)) ” &&
  “ (GroupsArea xs ys tags len g area) ” &&
  “ forall (u : Int), forall (v : Int), (((((0 : Int) <= v) ∧ (v < u)) ∧ (u < g)) -> (GroupSeparated xs ys tags len u v)) ” &&
  “ forall (v : Int), ((((0 : Int) <= v) ∧ (v < h)) -> (GroupSeparated xs ys tags len g v)) ” &&
  “ (GroupBound xs tags len g 1 lx) ” &&
  “ (GroupBound xs tags len g (0 : Int) rx) ” &&
  “ (GroupBound ys tags len g 1 ly) ” &&
  “ (GroupBound ys tags len g (0 : Int) ty) ” &&
  “ ((0 : Int) <= lx) ” &&
  “ (lx <= rx) ” &&
  “ (rx <= 500) ” &&
  “ ((0 : Int) <= ly) ” &&
  “ (ly <= 501) ” &&
  “ ((-1) <= ty) ” &&
  “ (ty <= 500) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full y n ys)
  ** (intArray.full labels n tags)
  ** (intArray.full x n xs)

noncomputable def p1034_search_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= n)) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  ((( &( "group" ) )) # Int |->_)
  ** (intArray.full labels n tags)
  ** ((( &( "saved" ) )) # Int |-> ((Znth pos tags (0 : Int))))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def p1034_search_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) ,
forall (PreH1 : (group < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < n)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH11 : ((0 : Int) <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  ((( &( "lower" ) )) # Int |->_)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def p1034_search_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) ,
forall (PreH1 : (group < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < n)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH11 : ((0 : Int) <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  ((( &( "lower" ) )) # Int |->_)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_search_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval < best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
|--
  “ ((pos + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + 1)) ”

noncomputable def p1034_search_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval < best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_search_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full labels n ((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (retval_2))
|--
  “ ((group + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (group + 1)) ”

noncomputable def p1034_search_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full labels n ((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (retval_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_search_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full labels n ((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
|--
  “ ((group + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (group + 1)) ”

noncomputable def p1034_search_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full labels n ((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def p1034_search_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= n)) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full labels n tags)
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((Znth pos tags (0 : Int)) = ((@Znth Int) (pos) (tags) ((0 : Int)))) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= best) ” &&
  “ (best <= 250001) ” &&
  “ (AssignmentMinimum xs ys tags pos k (0 : Int) best best) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= n)) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags pos k (0 : Int) best best) ”
  &&  emp
)

noncomputable def p1034_search_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= n)) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (AssignmentMinimum xs ys tags pos k (0 : Int) best best)

noncomputable def p1034_search_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full labels n ((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < n) ” &&
  “ ((0 : Int) <= (group + 1)) ” &&
  “ ((group + 1) <= k) ” &&
  “ (saved = ((@Znth Int) (pos) (tags) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= best) ” &&
  “ (best <= 250001) ” &&
  “ (AssignmentMinimum xs ys tags pos k (group + 1) best retval_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags pos k (group + 1) best retval_2) ” &&
  “ (retval_2 <= best) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))) = tags) ”
  &&  emp
)

noncomputable def p1034_search_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (AssignmentMinimum xs ys tags pos k (group + 1) best retval_2)

noncomputable def p1034_search_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (retval_2 <= best)

noncomputable def p1034_search_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  ((0 : Int) <= retval_2)

noncomputable def p1034_search_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))) = tags)

noncomputable def p1034_search_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full labels n ((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < n) ” &&
  “ ((0 : Int) <= (group + 1)) ” &&
  “ ((group + 1) <= k) ” &&
  “ (saved = ((@Znth Int) (pos) (tags) ((0 : Int)))) ” &&
  “ ((0 : Int) <= best_2) ” &&
  “ (best_2 <= best) ” &&
  “ (best <= 250001) ” &&
  “ (AssignmentMinimum xs ys tags pos k (group + 1) best best_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags pos k (group + 1) best best_2) ” &&
  “ (((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))) = tags) ”
  &&  emp
)

noncomputable def p1034_search_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (AssignmentMinimum xs ys tags pos k (group + 1) best best_2)

noncomputable def p1034_search_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (((@replace_Znth Int) (pos) (saved) (((@replace_Znth Int) (pos) (group) (tags)))) = tags)

noncomputable def p1034_search_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) ,
forall (PreH1 : (group >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < n)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH11 : ((0 : Int) <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (AssignmentMinimum xs ys tags pos k k best best_2) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) ,
forall (PreH1 : (group >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < n)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH11 : ((0 : Int) <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags pos k k best best_2) ”
  &&  emp
)

noncomputable def p1034_search_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) ,
forall (PreH1 : (group >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < n)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH11 : ((0 : Int) <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (AssignmentMinimum xs ys tags pos k k best best_2)

noncomputable def p1034_search_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval)) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos <= n)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH17 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (AssignmentMinimum xs ys tags pos k k best best) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval)) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos <= n)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH17 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags n k k best best) ”
  &&  emp
)

noncomputable def p1034_search_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval >= best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval)) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos <= n)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH17 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (AssignmentMinimum xs ys tags n k k best best)

noncomputable def p1034_search_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval)) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos <= n)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH17 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (AssignmentMinimum xs ys tags pos k k best retval) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval)) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos <= n)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH17 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  TT && emp 
|--
  “ (AssignmentMinimum xs ys tags n k k best retval) ”
  &&  emp
)

noncomputable def p1034_search_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (pos : Int) (best : Int) (retval : Int) ,
forall (PreH1 : (retval < best)) (PreH2 : (AssignmentEvaluation xs ys tags n k retval)) (PreH3 : (pos = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos <= n)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 250001)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH17 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (AssignmentMinimum xs ys tags n k k best retval)

noncomputable def p1034_search_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= n)) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ (pos = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= n) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 250001) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)

noncomputable def p1034_search_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) ,
forall (PreH1 : (pos ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos <= n)) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 250001)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (pos ≠ n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= n) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 250001) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (((labels + (pos * sizeof(INT)))) # Int |-> ((Znth pos tags (0 : Int))))
  ** (intArray.missing_i labels pos (0 : Int) n tags)
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)

noncomputable def p1034_search_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) ,
forall (PreH1 : (group < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < n)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH11 : ((0 : Int) <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (group < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < n) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group <= k) ” &&
  “ (saved = ((@Znth Int) (pos) (tags) ((0 : Int)))) ” &&
  “ ((0 : Int) <= best_2) ” &&
  “ (best_2 <= best) ” &&
  “ (best <= 250001) ” &&
  “ (AssignmentMinimum xs ys tags pos k group best best_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (((labels + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i labels pos (0 : Int) n tags)
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)

noncomputable def p1034_search_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) ,
forall (PreH1 : (group < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((0 : Int) <= pos)) (PreH7 : (pos < n)) (PreH8 : ((0 : Int) <= group)) (PreH9 : (group <= k)) (PreH10 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH11 : ((0 : Int) <= best_2)) (PreH12 : (best_2 <= best)) (PreH13 : (best <= 250001)) (PreH14 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= (pos + 1)) ” &&
  “ ((pos + 1) <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ (group < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < n) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group <= k) ” &&
  “ (saved = ((@Znth Int) (pos) (tags) ((0 : Int)))) ” &&
  “ ((0 : Int) <= best_2) ” &&
  “ (best_2 <= best) ” &&
  “ (best <= 250001) ” &&
  “ (AssignmentMinimum xs ys tags pos k group best best_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))

noncomputable def p1034_search_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval < best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
|--
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) ((pos + 1)) (((@replace_Znth Int) (pos) (group) (tags))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((pos + 1)) (((@replace_Znth Int) (pos) (group) (tags))))) ”
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (best_2 <= INT_MAX)) (PreH2 : (saved <= INT_MAX)) (PreH3 : (group <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (best_2 >= INT_MIN)) (PreH9 : (saved >= INT_MIN)) (PreH10 : (group >= INT_MIN)) (PreH11 : (pos >= INT_MIN)) (PreH12 : (k >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (retval < best_2)) (PreH16 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH17 : (group < k)) (PreH18 : (1 <= n)) (PreH19 : (n <= 50)) (PreH20 : (1 <= k)) (PreH21 : (k <= 4)) (PreH22 : ((0 : Int) <= pos)) (PreH23 : (pos < n)) (PreH24 : ((0 : Int) <= group)) (PreH25 : (group <= k)) (PreH26 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH27 : ((0 : Int) <= best_2)) (PreH28 : (best_2 <= best)) (PreH29 : (best <= 250001)) (PreH30 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH36 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((pos + 1)) (((@replace_Znth Int) (pos) (group) (tags))))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) ((pos + 1)) (((@replace_Znth Int) (pos) (group) (tags))))) ”
)

noncomputable def p1034_search_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (best_2 <= INT_MAX)) (PreH2 : (saved <= INT_MAX)) (PreH3 : (group <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (best_2 >= INT_MIN)) (PreH9 : (saved >= INT_MIN)) (PreH10 : (group >= INT_MIN)) (PreH11 : (pos >= INT_MIN)) (PreH12 : (k >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (retval < best_2)) (PreH16 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH17 : (group < k)) (PreH18 : (1 <= n)) (PreH19 : (n <= 50)) (PreH20 : (1 <= k)) (PreH21 : (k <= 4)) (PreH22 : ((0 : Int) <= pos)) (PreH23 : (pos < n)) (PreH24 : ((0 : Int) <= group)) (PreH25 : (group <= k)) (PreH26 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH27 : ((0 : Int) <= best_2)) (PreH28 : (best_2 <= best)) (PreH29 : (best <= 250001)) (PreH30 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH36 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((pos + 1)) (((@replace_Znth Int) (pos) (group) (tags))))) ”

noncomputable def p1034_search_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (best_2 <= INT_MAX)) (PreH2 : (saved <= INT_MAX)) (PreH3 : (group <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (best_2 >= INT_MIN)) (PreH9 : (saved >= INT_MIN)) (PreH10 : (group >= INT_MIN)) (PreH11 : (pos >= INT_MIN)) (PreH12 : (k >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (retval < best_2)) (PreH16 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH17 : (group < k)) (PreH18 : (1 <= n)) (PreH19 : (n <= 50)) (PreH20 : (1 <= k)) (PreH21 : (k <= 4)) (PreH22 : ((0 : Int) <= pos)) (PreH23 : (pos < n)) (PreH24 : ((0 : Int) <= group)) (PreH25 : (group <= k)) (PreH26 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH27 : ((0 : Int) <= best_2)) (PreH28 : (best_2 <= best)) (PreH29 : (best <= 250001)) (PreH30 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH36 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
  ** ((( &( "lower" ) )) # Int |-> (retval))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "group" ) )) # Int |-> (group))
  ** ((( &( "saved" ) )) # Int |-> (saved))
  ** ((( &( "best" ) )) # Int |-> (best_2))
|--
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) ((pos + 1)) (((@replace_Znth Int) (pos) (group) (tags))))) ”

noncomputable def p1034_search_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval < best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= (pos + 1)) ” &&
  “ ((pos + 1) <= n) ” &&
  “ ((0 : Int) <= best_2) ” &&
  “ (best_2 <= 250001) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((pos + 1)) (((@replace_Znth Int) (pos) (group) (tags))))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) ((pos + 1)) (((@replace_Znth Int) (pos) (group) (tags))))) ” &&
  “ (retval < best_2) ” &&
  “ (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval) ” &&
  “ (group < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < n) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group <= k) ” &&
  “ (saved = ((@Znth Int) (pos) (tags) ((0 : Int)))) ” &&
  “ ((0 : Int) <= best_2) ” &&
  “ (best_2 <= best) ” &&
  “ (best <= 250001) ” &&
  “ (AssignmentMinimum xs ys tags pos k group best best_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))

noncomputable def p1034_search_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  p1034_search_partial_solve_wit_5_pure (programVariables := programVariables) -> p1034_search_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def p1034_search_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2)) (PreH2 : (retval < best_2)) (PreH3 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH4 : (group < k)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((0 : Int) <= pos)) (PreH10 : (pos < n)) (PreH11 : ((0 : Int) <= group)) (PreH12 : (group <= k)) (PreH13 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH14 : ((0 : Int) <= best_2)) (PreH15 : (best_2 <= best)) (PreH16 : (best <= 250001)) (PreH17 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH23 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
|--
  “ (AssignmentMinimum xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k k best_2 retval_2) ” &&
  “ (retval < best_2) ” &&
  “ (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval) ” &&
  “ (group < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < n) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group <= k) ” &&
  “ (saved = ((@Znth Int) (pos) (tags) ((0 : Int)))) ” &&
  “ ((0 : Int) <= best_2) ” &&
  “ (best_2 <= best) ” &&
  “ (best <= 250001) ” &&
  “ (AssignmentMinimum xs ys tags pos k group best best_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (((labels + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i labels pos (0 : Int) n ((@replace_Znth Int) (pos) (group) (tags)))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)

noncomputable def p1034_search_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (pos : Int) (best : Int) (group : Int) (saved : Int) (best_2 : Int) (retval : Int) ,
forall (PreH1 : (retval >= best_2)) (PreH2 : (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval)) (PreH3 : (group < k)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (1 <= k)) (PreH7 : (k <= 4)) (PreH8 : ((0 : Int) <= pos)) (PreH9 : (pos < n)) (PreH10 : ((0 : Int) <= group)) (PreH11 : (group <= k)) (PreH12 : (saved = ((@Znth Int) (pos) (tags) ((0 : Int))))) (PreH13 : ((0 : Int) <= best_2)) (PreH14 : (best_2 <= best)) (PreH15 : (best <= 250001)) (PreH16 : (AssignmentMinimum xs ys tags pos k group best best_2)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags)))) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n ((@replace_Znth Int) (pos) (group) (tags)))
|--
  “ (retval >= best_2) ” &&
  “ (AssignmentEvaluation xs ys ((@replace_Znth Int) (pos) (group) (tags)) (pos + 1) k retval) ” &&
  “ (group < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos < n) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group <= k) ” &&
  “ (saved = ((@Znth Int) (pos) (tags) ((0 : Int)))) ” &&
  “ ((0 : Int) <= best_2) ” &&
  “ (best_2 <= best) ” &&
  “ (best <= 250001) ” &&
  “ (AssignmentMinimum xs ys tags pos k group best best_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (((labels + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i labels pos (0 : Int) n ((@replace_Znth Int) (pos) (group) (tags)))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)

noncomputable def P1034_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (1 <= k)) (PreH4 : (k <= 4)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1034_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (1 <= k)) (PreH4 : (k <= 4)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (250001 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 250001) ”

noncomputable def P1034_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys tags (0 : Int) k k 250001 retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ( SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib.Spec  xs ys k retval) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys tags (0 : Int) k k 250001 retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib.Spec  xs ys k retval) ”
  &&  emp
)

noncomputable def P1034_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (AssignmentMinimum xs ys tags (0 : Int) k k 250001 retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (1 <= k)) (PreH5 : (k <= 4)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ( SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib.Spec  xs ys k retval)

noncomputable def P1034_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (1 <= k)) (PreH4 : (k <= 4)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tags))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tags))) ”
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tags))) ”
)

noncomputable def P1034_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tags))) ”

noncomputable def P1034_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (1 <= k)) (PreH8 : (k <= 4)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "labels" ) )) # Ptr |-> (labels))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tags))) ”

noncomputable def P1034_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (tags : (List Int)) (x : Int) (y : Int) (labels : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50)) (PreH3 : (1 <= k)) (PreH4 : (k <= 4)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (500)) xs)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (500)) ys)) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)
|--
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= 250001) ” &&
  “ (250001 <= 250001) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tags))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)

noncomputable def P1034_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  P1034_partial_solve_wit_1_pure (programVariables := programVariables) -> P1034_partial_solve_wit_1_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_p1034_bound_safety_wit_1 : p1034_bound_safety_wit_1 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_2 : p1034_bound_safety_wit_2 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_3 : p1034_bound_safety_wit_3 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_4 : p1034_bound_safety_wit_4 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_5 : p1034_bound_safety_wit_5 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_6 : p1034_bound_safety_wit_6 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_7 : p1034_bound_safety_wit_7 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_8 : p1034_bound_safety_wit_8 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_9 : p1034_bound_safety_wit_9 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_10 : p1034_bound_safety_wit_10 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_11 : p1034_bound_safety_wit_11 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_12 : p1034_bound_safety_wit_12 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_13 : p1034_bound_safety_wit_13 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_14 : p1034_bound_safety_wit_14 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_15 : p1034_bound_safety_wit_15 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_16 : p1034_bound_safety_wit_16 (programVariables := programVariables)
  proof_of_p1034_bound_safety_wit_17 : p1034_bound_safety_wit_17 (programVariables := programVariables)
  proof_of_p1034_bound_partial_solve_wit_1 : p1034_bound_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_p1034_bound_partial_solve_wit_2 : p1034_bound_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_1 : p1034_evaluate_safety_wit_1 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_2 : p1034_evaluate_safety_wit_2 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_3 : p1034_evaluate_safety_wit_3 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_4 : p1034_evaluate_safety_wit_4 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_5 : p1034_evaluate_safety_wit_5 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_6 : p1034_evaluate_safety_wit_6 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_7 : p1034_evaluate_safety_wit_7 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_8 : p1034_evaluate_safety_wit_8 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_9 : p1034_evaluate_safety_wit_9 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_10 : p1034_evaluate_safety_wit_10 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_11 : p1034_evaluate_safety_wit_11 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_12 : p1034_evaluate_safety_wit_12 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_13 : p1034_evaluate_safety_wit_13 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_14 : p1034_evaluate_safety_wit_14 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_15 : p1034_evaluate_safety_wit_15 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_16 : p1034_evaluate_safety_wit_16 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_17 : p1034_evaluate_safety_wit_17 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_18 : p1034_evaluate_safety_wit_18 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_19 : p1034_evaluate_safety_wit_19 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_20 : p1034_evaluate_safety_wit_20 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_21 : p1034_evaluate_safety_wit_21 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_22 : p1034_evaluate_safety_wit_22 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_23 : p1034_evaluate_safety_wit_23 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_24 : p1034_evaluate_safety_wit_24 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_25 : p1034_evaluate_safety_wit_25 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_26 : p1034_evaluate_safety_wit_26 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_27 : p1034_evaluate_safety_wit_27 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_28 : p1034_evaluate_safety_wit_28 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_29 : p1034_evaluate_safety_wit_29 (programVariables := programVariables)
  proof_of_p1034_evaluate_safety_wit_30 : p1034_evaluate_safety_wit_30 (programVariables := programVariables)
  proof_of_p1034_evaluate_partial_solve_wit_1 : p1034_evaluate_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_p1034_evaluate_partial_solve_wit_2 : p1034_evaluate_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_p1034_evaluate_partial_solve_wit_3 : p1034_evaluate_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_p1034_evaluate_partial_solve_wit_4 : p1034_evaluate_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_p1034_evaluate_partial_solve_wit_5 : p1034_evaluate_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_p1034_evaluate_partial_solve_wit_6 : p1034_evaluate_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_p1034_evaluate_partial_solve_wit_7 : p1034_evaluate_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_p1034_evaluate_partial_solve_wit_8 : p1034_evaluate_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_1 : p1034_search_safety_wit_1 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_2 : p1034_search_safety_wit_2 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_3 : p1034_search_safety_wit_3 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_4 : p1034_search_safety_wit_4 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_5 : p1034_search_safety_wit_5 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_6 : p1034_search_safety_wit_6 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_7 : p1034_search_safety_wit_7 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_8 : p1034_search_safety_wit_8 (programVariables := programVariables)
  proof_of_p1034_search_safety_wit_9 : p1034_search_safety_wit_9 (programVariables := programVariables)
  proof_of_p1034_search_partial_solve_wit_1 : p1034_search_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_p1034_search_partial_solve_wit_2 : p1034_search_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_p1034_search_partial_solve_wit_3 : p1034_search_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_p1034_search_partial_solve_wit_4 : p1034_search_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_p1034_search_partial_solve_wit_5 : p1034_search_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_p1034_search_partial_solve_wit_6 : p1034_search_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_p1034_search_partial_solve_wit_7 : p1034_search_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_P1034_safety_wit_1 : P1034_safety_wit_1 (programVariables := programVariables)
  proof_of_P1034_safety_wit_2 : P1034_safety_wit_2 (programVariables := programVariables)
  proof_of_P1034_partial_solve_wit_1 : P1034_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_p1034_bound_entail_wit_1_1 : p1034_bound_entail_wit_1_1 (programVariables := programVariables)
  proof_of_p1034_bound_entail_wit_1_2 : p1034_bound_entail_wit_1_2 (programVariables := programVariables)
  proof_of_p1034_bound_entail_wit_2_1 : p1034_bound_entail_wit_2_1 (programVariables := programVariables)
  proof_of_p1034_bound_entail_wit_2_2 : p1034_bound_entail_wit_2_2 (programVariables := programVariables)
  proof_of_p1034_bound_entail_wit_2_3 : p1034_bound_entail_wit_2_3 (programVariables := programVariables)
  proof_of_p1034_bound_entail_wit_2_4 : p1034_bound_entail_wit_2_4 (programVariables := programVariables)
  proof_of_p1034_bound_entail_wit_2_5 : p1034_bound_entail_wit_2_5 (programVariables := programVariables)
  proof_of_p1034_bound_return_wit_1 : p1034_bound_return_wit_1 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_1 : p1034_evaluate_entail_wit_1 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_2 : p1034_evaluate_entail_wit_2 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_3_1 : p1034_evaluate_entail_wit_3_1 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_3_2 : p1034_evaluate_entail_wit_3_2 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_3_3 : p1034_evaluate_entail_wit_3_3 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_3_4 : p1034_evaluate_entail_wit_3_4 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_3_5 : p1034_evaluate_entail_wit_3_5 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_4_1 : p1034_evaluate_entail_wit_4_1 (programVariables := programVariables)
  proof_of_p1034_evaluate_entail_wit_4_2 : p1034_evaluate_entail_wit_4_2 (programVariables := programVariables)
  proof_of_p1034_evaluate_return_wit_1 : p1034_evaluate_return_wit_1 (programVariables := programVariables)
  proof_of_p1034_evaluate_return_wit_2 : p1034_evaluate_return_wit_2 (programVariables := programVariables)
  proof_of_p1034_search_entail_wit_1 : p1034_search_entail_wit_1 (programVariables := programVariables)
  proof_of_p1034_search_entail_wit_2_1 : p1034_search_entail_wit_2_1 (programVariables := programVariables)
  proof_of_p1034_search_entail_wit_2_2 : p1034_search_entail_wit_2_2 (programVariables := programVariables)
  proof_of_p1034_search_return_wit_1 : p1034_search_return_wit_1 (programVariables := programVariables)
  proof_of_p1034_search_return_wit_2 : p1034_search_return_wit_2 (programVariables := programVariables)
  proof_of_p1034_search_return_wit_3 : p1034_search_return_wit_3 (programVariables := programVariables)
  proof_of_p1034_search_partial_solve_wit_5_pure : p1034_search_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_P1034_return_wit_1 : P1034_return_wit_1 (programVariables := programVariables)
  proof_of_P1034_partial_solve_wit_1_pure : P1034_partial_solve_wit_1_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_goal
