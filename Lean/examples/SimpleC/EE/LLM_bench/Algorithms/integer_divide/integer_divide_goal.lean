import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program
import SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance integer_divide_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def divide_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (n : Int) (p : Int) ,
forall (PreH1 : (n = original)) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) ,
  ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.undef_full p original)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def divide_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (n : Int) (p : Int) ,
forall (PreH1 : (n = original)) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (intArray.undef_full p original)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def divide_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (1 <= original)) (PreH2 : (original <= INT_MAX)) (PreH3 : (1 <= n)) (PreH4 : (n <= original)) (PreH5 : (2 <= i)) (PreH6 : (i <= original)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt < original)) (PreH10 : (((@Zlength Int) (factors)) = cnt)) (PreH11 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((n ≠ (INT_MIN)) ∨ (i ≠ (-1))) ” &&
  “ (i ≠ (0 : Int)) ”

noncomputable def divide_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (1 <= original)) (PreH2 : (original <= INT_MAX)) (PreH3 : (1 <= n)) (PreH4 : (n <= original)) (PreH5 : (2 <= i)) (PreH6 : (i <= original)) (PreH7 : (n = 1)) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt < original)) (PreH10 : (((@Zlength Int) (factors)) = cnt)) (PreH11 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((n ≠ (INT_MIN)) ∨ (i ≠ (-1))) ” &&
  “ (i ≠ (0 : Int)) ”

noncomputable def divide_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (1 <= original)) (PreH2 : (original <= INT_MAX)) (PreH3 : (1 <= n)) (PreH4 : (n <= original)) (PreH5 : (2 <= i)) (PreH6 : (i <= original)) (PreH7 : (n = 1)) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt < original)) (PreH10 : (((@Zlength Int) (factors)) = cnt)) (PreH11 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def divide_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (1 <= original)) (PreH2 : (original <= INT_MAX)) (PreH3 : (1 <= n)) (PreH4 : (n <= original)) (PreH5 : (2 <= i)) (PreH6 : (i <= original)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt < original)) (PreH10 : (((@Zlength Int) (factors)) = cnt)) (PreH11 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def divide_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (n = 1)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((cnt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + 1)) ”

noncomputable def divide_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (n = 1)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def divide_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((cnt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + 1)) ”

noncomputable def divide_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def divide_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (n = 1)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  (intArray.seg p 1 ((1 + cnt) + 1) (factors ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg p ((1 + cnt) + 1) original)
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg p (0 : Int) 1)
|--
  “ ((n ≠ (INT_MIN)) ∨ (i ≠ (-1))) ” &&
  “ (i ≠ (0 : Int)) ”

noncomputable def divide_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  (intArray.seg p 1 ((1 + cnt) + 1) (factors ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg p ((1 + cnt) + 1) original)
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg p (0 : Int) 1)
|--
  “ ((n ≠ (INT_MIN)) ∨ (i ≠ (-1))) ” &&
  “ (i ≠ (0 : Int)) ”

noncomputable def divide_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Z.rem n i) ≠ (0 : Int))) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) (PreH4 : (1 <= n)) (PreH5 : (n <= original)) (PreH6 : (2 <= i)) (PreH7 : (i <= original)) (PreH8 : (n = 1)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt < original)) (PreH11 : (((@Zlength Int) (factors)) = cnt)) (PreH12 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def divide_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Z.rem n i) ≠ (0 : Int))) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) (PreH4 : (1 <= n)) (PreH5 : (n <= original)) (PreH6 : (2 <= i)) (PreH7 : (i <= original)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt < original)) (PreH11 : (((@Zlength Int) (factors)) = cnt)) (PreH12 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def divide_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : ((Z.rem n i) ≠ (0 : Int))) (PreH3 : (1 <= original)) (PreH4 : (original <= INT_MAX)) (PreH5 : (1 <= n)) (PreH6 : (n <= original)) (PreH7 : (2 <= i)) (PreH8 : (i <= original)) (PreH9 : (n = 1)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt < original)) (PreH12 : (((@Zlength Int) (factors)) = cnt)) (PreH13 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ False ”

noncomputable def divide_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : ((Z.rem n i) ≠ (0 : Int))) (PreH3 : (1 <= original)) (PreH4 : (original <= INT_MAX)) (PreH5 : (1 <= n)) (PreH6 : (n <= original)) (PreH7 : (2 <= i)) (PreH8 : (i <= original)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt < original)) (PreH12 : (((@Zlength Int) (factors)) = cnt)) (PreH13 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ False ”

noncomputable def divide_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i < INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (n ≠ 1)) (PreH7 : ((Z.rem n i) ≠ (0 : Int))) (PreH8 : (1 <= original)) (PreH9 : (original <= INT_MAX)) (PreH10 : (1 <= n)) (PreH11 : (n <= original)) (PreH12 : (2 <= i)) (PreH13 : (i <= original)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt < original)) (PreH17 : (((@Zlength Int) (factors)) = cnt)) (PreH18 : (FactorizationProgress original factors n i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def divide_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i < INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (n ≠ 1)) (PreH7 : ((Z.rem n i) ≠ (0 : Int))) (PreH8 : (1 <= original)) (PreH9 : (original <= INT_MAX)) (PreH10 : (1 <= n)) (PreH11 : (n <= original)) (PreH12 : (2 <= i)) (PreH13 : (i <= original)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt < original)) (PreH17 : (((@Zlength Int) (factors)) = cnt)) (PreH18 : (FactorizationProgress original factors n i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def divide_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original : Int) (n : Int) (p : Int) ,
forall (PreH1 : (n = original)) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) ,
  (intArray.undef_full p original)
|--
  EX factors : (List Int),
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= INT_MAX) ” &&
  “ (2 <= (original + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < original) ” &&
  “ (((@Zlength Int) (factors)) = (0 : Int)) ” &&
  “ (FactorizationProgress original factors n 2) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + (0 : Int)) factors)
  ** (intArray.undef_seg p (1 + (0 : Int)) original)
) ∨
(
forall (original : Int) (n : Int) (p : Int) ,
forall (PreH1 : (n = original)) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) ,
  (intArray.undef_full p original)
|--
  EX factors : (List Int),
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= INT_MAX) ” &&
  “ (2 <= (original + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < original) ” &&
  “ (((@Zlength Int) (factors)) = (0 : Int)) ” &&
  “ (FactorizationProgress original factors n 2) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + (0 : Int)) factors)
  ** (intArray.undef_seg p (1 + (0 : Int)) original)
)

noncomputable def divide_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) (PreH4 : (1 <= n)) (PreH5 : (n <= original)) (PreH6 : (2 <= i)) (PreH7 : (i <= INT_MAX)) (PreH8 : (i <= (original + 1))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt < original)) (PreH11 : (((@Zlength Int) (factors)) = cnt)) (PreH12 : (FactorizationProgress original factors n i)) ,
  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  EX factors_2 : (List Int),
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt < original) ” &&
  “ (((@Zlength Int) (factors_2)) = cnt) ” &&
  “ (FactorizationProgress original factors_2 n i) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors_2)
  ** (intArray.undef_seg p (1 + cnt) original)

noncomputable def divide_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Z.rem n i) = (0 : Int))) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) (PreH4 : (1 <= n)) (PreH5 : (n <= original)) (PreH6 : (2 <= i)) (PreH7 : (i <= original)) (PreH8 : (n = 1)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt < original)) (PreH11 : (((@Zlength Int) (factors)) = cnt)) (PreH12 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  (“ ((cnt + 1) < original) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem n i) = (0 : Int)) ” &&
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ (n = 1) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt < original) ” &&
  “ (((@Zlength Int) (factors)) = cnt) ” &&
  “ (FactorizationProgress original factors n i) ”
  &&  ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original))
  ||
  (EX factors_2 : (List Int), EX n_2 : Int, EX i_2 : Int, EX cnt_2 : Int,
  “ ((cnt_2 + 1) < original) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (n_2 <= INT_MAX) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (n_2 >= INT_MIN) ” &&
  “ ((Z.rem n_2 i_2) = (0 : Int)) ” &&
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= original) ” &&
  “ (2 <= i_2) ” &&
  “ (i_2 <= original) ” &&
  “ (i_2 <= n_2) ” &&
  “ ((0 : Int) <= cnt_2) ” &&
  “ (cnt_2 < original) ” &&
  “ (((@Zlength Int) (factors_2)) = cnt_2) ” &&
  “ (FactorizationProgress original factors_2 n_2 i_2) ”
  &&  ((( &( "cnt" ) )) # Int |-> (cnt_2))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt_2) factors_2)
  ** (intArray.undef_seg p (1 + cnt_2) original))

noncomputable def divide_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((Z.rem n i) = (0 : Int))) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) (PreH4 : (1 <= n)) (PreH5 : (n <= original)) (PreH6 : (2 <= i)) (PreH7 : (i <= original)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt < original)) (PreH11 : (((@Zlength Int) (factors)) = cnt)) (PreH12 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  (EX factors_2 : (List Int), EX n_2 : Int, EX i_2 : Int, EX cnt_2 : Int,
  “ ((cnt_2 + 1) < original) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (n_2 <= INT_MAX) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (n_2 >= INT_MIN) ” &&
  “ ((Z.rem n_2 i_2) = (0 : Int)) ” &&
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= original) ” &&
  “ (2 <= i_2) ” &&
  “ (i_2 <= original) ” &&
  “ (n_2 = 1) ” &&
  “ ((0 : Int) <= cnt_2) ” &&
  “ (cnt_2 < original) ” &&
  “ (((@Zlength Int) (factors_2)) = cnt_2) ” &&
  “ (FactorizationProgress original factors_2 n_2 i_2) ”
  &&  ((( &( "cnt" ) )) # Int |-> (cnt_2))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt_2) factors_2)
  ** (intArray.undef_seg p (1 + cnt_2) original))
  ||
  (“ ((cnt + 1) < original) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem n i) = (0 : Int)) ” &&
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt < original) ” &&
  “ (((@Zlength Int) (factors)) = cnt) ” &&
  “ (FactorizationProgress original factors n i) ”
  &&  ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original))

noncomputable def divide_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (n = 1)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  (intArray.seg p 1 ((1 + cnt) + 1) (factors ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg p ((1 + cnt) + 1) original)
  ** (intArray.undef_seg p (0 : Int) 1)
|--
  (EX factors_2 : (List Int),
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= (Z.quot n i)) ” &&
  “ ((Z.quot n i) <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ ((Z.quot n i) = 1) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) < original) ” &&
  “ (((@Zlength Int) (factors_2)) = (cnt + 1)) ” &&
  “ (FactorizationProgress original factors_2 (Z.quot n i) i) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + (cnt + 1)) factors_2)
  ** (intArray.undef_seg p (1 + (cnt + 1)) original))
  ||
  (EX factors_2 : (List Int),
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= (Z.quot n i)) ” &&
  “ ((Z.quot n i) <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ (i <= (Z.quot n i)) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) < original) ” &&
  “ (((@Zlength Int) (factors_2)) = (cnt + 1)) ” &&
  “ (FactorizationProgress original factors_2 (Z.quot n i) i) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + (cnt + 1)) factors_2)
  ** (intArray.undef_seg p (1 + (cnt + 1)) original))

noncomputable def divide_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  (intArray.seg p 1 ((1 + cnt) + 1) (factors ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg p ((1 + cnt) + 1) original)
  ** (intArray.undef_seg p (0 : Int) 1)
|--
  (EX factors_2 : (List Int),
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= (Z.quot n i)) ” &&
  “ ((Z.quot n i) <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ ((Z.quot n i) = 1) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) < original) ” &&
  “ (((@Zlength Int) (factors_2)) = (cnt + 1)) ” &&
  “ (FactorizationProgress original factors_2 (Z.quot n i) i) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + (cnt + 1)) factors_2)
  ** (intArray.undef_seg p (1 + (cnt + 1)) original))
  ||
  (EX factors_2 : (List Int),
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= (Z.quot n i)) ” &&
  “ ((Z.quot n i) <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ (i <= (Z.quot n i)) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) < original) ” &&
  “ (((@Zlength Int) (factors_2)) = (cnt + 1)) ” &&
  “ (FactorizationProgress original factors_2 (Z.quot n i) i) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + (cnt + 1)) factors_2)
  ** (intArray.undef_seg p (1 + (cnt + 1)) original))

noncomputable def divide_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (n ≠ 1)) (PreH2 : ((Z.rem n i) ≠ (0 : Int))) (PreH3 : (1 <= original)) (PreH4 : (original <= INT_MAX)) (PreH5 : (1 <= n)) (PreH6 : (n <= original)) (PreH7 : (2 <= i)) (PreH8 : (i <= original)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt < original)) (PreH12 : (((@Zlength Int) (factors)) = cnt)) (PreH13 : (FactorizationProgress original factors n i)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ (i < INT_MAX) ” &&
  “ (cnt <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (cnt >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n ≠ 1) ” &&
  “ ((Z.rem n i) ≠ (0 : Int)) ” &&
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt < original) ” &&
  “ (((@Zlength Int) (factors)) = cnt) ” &&
  “ (FactorizationProgress original factors n i) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
) ∨
(
forall (original : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (n ≠ 1)) (PreH8 : ((Z.rem n i) ≠ (0 : Int))) (PreH9 : (1 <= original)) (PreH10 : (original <= INT_MAX)) (PreH11 : (1 <= n)) (PreH12 : (n <= original)) (PreH13 : (2 <= i)) (PreH14 : (i <= original)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt < original)) (PreH18 : (((@Zlength Int) (factors)) = cnt)) (PreH19 : (FactorizationProgress original factors n i)) ,
  TT && emp 
|--
  “ (i < INT_MAX) ”
  &&  emp
)

noncomputable def divide_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (cnt <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (n ≠ 1)) (PreH8 : ((Z.rem n i) ≠ (0 : Int))) (PreH9 : (1 <= original)) (PreH10 : (original <= INT_MAX)) (PreH11 : (1 <= n)) (PreH12 : (n <= original)) (PreH13 : (2 <= i)) (PreH14 : (i <= original)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= cnt)) (PreH17 : (cnt < original)) (PreH18 : (((@Zlength Int) (factors)) = cnt)) (PreH19 : (FactorizationProgress original factors n i)) ,
  (i < INT_MAX)

noncomputable def divide_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i < INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (n ≠ 1)) (PreH7 : ((Z.rem n i) ≠ (0 : Int))) (PreH8 : (1 <= original)) (PreH9 : (original <= INT_MAX)) (PreH10 : (1 <= n)) (PreH11 : (n <= original)) (PreH12 : (2 <= i)) (PreH13 : (i <= original)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt < original)) (PreH17 : (((@Zlength Int) (factors)) = cnt)) (PreH18 : (FactorizationProgress original factors n i)) ,
  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  EX factors_2 : (List Int),
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((i + 1) <= (original + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt < original) ” &&
  “ (((@Zlength Int) (factors_2)) = cnt) ” &&
  “ (FactorizationProgress original factors_2 n (i + 1)) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors_2)
  ** (intArray.undef_seg p (1 + cnt) original)
) ∨
(
forall (original : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i < INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (n ≠ 1)) (PreH7 : ((Z.rem n i) ≠ (0 : Int))) (PreH8 : (1 <= original)) (PreH9 : (original <= INT_MAX)) (PreH10 : (1 <= n)) (PreH11 : (n <= original)) (PreH12 : (2 <= i)) (PreH13 : (i <= original)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt < original)) (PreH17 : (((@Zlength Int) (factors)) = cnt)) (PreH18 : (FactorizationProgress original factors n i)) ,
  TT && emp 
|--
  “ (FactorizationProgress original factors n (i + 1)) ”
  &&  emp
)

noncomputable def divide_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i < INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : (n ≠ 1)) (PreH7 : ((Z.rem n i) ≠ (0 : Int))) (PreH8 : (1 <= original)) (PreH9 : (original <= INT_MAX)) (PreH10 : (1 <= n)) (PreH11 : (n <= original)) (PreH12 : (2 <= i)) (PreH13 : (i <= original)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt < original)) (PreH17 : (((@Zlength Int) (factors)) = cnt)) (PreH18 : (FactorizationProgress original factors n i)) ,
  (FactorizationProgress original factors n (i + 1))

noncomputable def divide_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) (PreH4 : (1 <= n)) (PreH5 : (n <= original)) (PreH6 : (2 <= i)) (PreH7 : (i <= INT_MAX)) (PreH8 : (i <= (original + 1))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt < original)) (PreH11 : (((@Zlength Int) (factors)) = cnt)) (PreH12 : (FactorizationProgress original factors n i)) ,
  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  EX factors_2 : (List Int),
  “ (PrimeFactorization original factors_2) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + ((@Zlength Int) (factors_2))) factors_2)
  ** (intArray.undef_seg p (1 + ((@Zlength Int) (factors_2))) original)
) ∨
(
forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= original)) (PreH3 : (original <= INT_MAX)) (PreH4 : (1 <= n)) (PreH5 : (n <= original)) (PreH6 : (2 <= i)) (PreH7 : (i <= INT_MAX)) (PreH8 : (i <= (original + 1))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt < original)) (PreH11 : (((@Zlength Int) (factors)) = cnt)) (PreH12 : (FactorizationProgress original factors n i)) ,
  (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  EX factors_2 : (List Int),
  “ (PrimeFactorization original factors_2) ”
  &&  (intArray.seg p 1 (1 + ((@Zlength Int) (factors_2))) factors_2)
  ** (intArray.undef_seg p (1 + ((@Zlength Int) (factors_2))) original)
)

noncomputable def divide_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : ((Z.rem n i) ≠ (0 : Int))) (PreH3 : (1 <= original)) (PreH4 : (original <= INT_MAX)) (PreH5 : (1 <= n)) (PreH6 : (n <= original)) (PreH7 : (2 <= i)) (PreH8 : (i <= original)) (PreH9 : (n = 1)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt < original)) (PreH12 : (((@Zlength Int) (factors)) = cnt)) (PreH13 : (FactorizationProgress original factors n i)) ,
  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  EX factors_2 : (List Int),
  “ (PrimeFactorization original factors_2) ”
  &&  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + ((@Zlength Int) (factors_2))) factors_2)
  ** (intArray.undef_seg p (1 + ((@Zlength Int) (factors_2))) original)
) ∨
(
forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : ((Z.rem n i) ≠ (0 : Int))) (PreH3 : (1 <= original)) (PreH4 : (original <= INT_MAX)) (PreH5 : (1 <= n)) (PreH6 : (n <= original)) (PreH7 : (2 <= i)) (PreH8 : (i <= original)) (PreH9 : (n = 1)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt < original)) (PreH12 : (((@Zlength Int) (factors)) = cnt)) (PreH13 : (FactorizationProgress original factors n i)) ,
  (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  EX factors_2 : (List Int),
  “ (PrimeFactorization original factors_2) ”
  &&  (intArray.seg p 1 (1 + ((@Zlength Int) (factors_2))) factors_2)
  ** (intArray.undef_seg p (1 + ((@Zlength Int) (factors_2))) original)
)

noncomputable def divide_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (n = 1)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((cnt + 1) < original) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem n i) = (0 : Int)) ” &&
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ (n = 1) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt < original) ” &&
  “ (((@Zlength Int) (factors)) = cnt) ” &&
  “ (FactorizationProgress original factors n i) ”
  &&  (((p + ((cnt + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i p (cnt + 1) (1 + cnt) original)
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)

noncomputable def divide_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original : Int) (p : Int) (factors : (List Int)) (n : Int) (i : Int) (cnt : Int) ,
forall (PreH1 : ((cnt + 1) < original)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Z.rem n i) = (0 : Int))) (PreH7 : (1 <= original)) (PreH8 : (original <= INT_MAX)) (PreH9 : (1 <= n)) (PreH10 : (n <= original)) (PreH11 : (2 <= i)) (PreH12 : (i <= original)) (PreH13 : (i <= n)) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt < original)) (PreH16 : (((@Zlength Int) (factors)) = cnt)) (PreH17 : (FactorizationProgress original factors n i)) ,
  (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)
  ** (intArray.undef_seg p (1 + cnt) original)
|--
  “ ((cnt + 1) < original) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem n i) = (0 : Int)) ” &&
  “ (1 <= original) ” &&
  “ (original <= INT_MAX) ” &&
  “ (1 <= n) ” &&
  “ (n <= original) ” &&
  “ (2 <= i) ” &&
  “ (i <= original) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt < original) ” &&
  “ (((@Zlength Int) (factors)) = cnt) ” &&
  “ (FactorizationProgress original factors n i) ”
  &&  (((p + ((cnt + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i p (cnt + 1) (1 + cnt) original)
  ** (intArray.undef_seg p (0 : Int) 1)
  ** (intArray.seg p 1 (1 + cnt) factors)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_divide_safety_wit_1 : divide_safety_wit_1 (programVariables := programVariables)
  proof_of_divide_safety_wit_2 : divide_safety_wit_2 (programVariables := programVariables)
  proof_of_divide_safety_wit_3 : divide_safety_wit_3 (programVariables := programVariables)
  proof_of_divide_safety_wit_4 : divide_safety_wit_4 (programVariables := programVariables)
  proof_of_divide_safety_wit_5 : divide_safety_wit_5 (programVariables := programVariables)
  proof_of_divide_safety_wit_6 : divide_safety_wit_6 (programVariables := programVariables)
  proof_of_divide_safety_wit_7 : divide_safety_wit_7 (programVariables := programVariables)
  proof_of_divide_safety_wit_8 : divide_safety_wit_8 (programVariables := programVariables)
  proof_of_divide_safety_wit_9 : divide_safety_wit_9 (programVariables := programVariables)
  proof_of_divide_safety_wit_10 : divide_safety_wit_10 (programVariables := programVariables)
  proof_of_divide_safety_wit_11 : divide_safety_wit_11 (programVariables := programVariables)
  proof_of_divide_safety_wit_12 : divide_safety_wit_12 (programVariables := programVariables)
  proof_of_divide_safety_wit_13 : divide_safety_wit_13 (programVariables := programVariables)
  proof_of_divide_safety_wit_14 : divide_safety_wit_14 (programVariables := programVariables)
  proof_of_divide_safety_wit_15 : divide_safety_wit_15 (programVariables := programVariables)
  proof_of_divide_safety_wit_16 : divide_safety_wit_16 (programVariables := programVariables)
  proof_of_divide_safety_wit_17 : divide_safety_wit_17 (programVariables := programVariables)
  proof_of_divide_safety_wit_18 : divide_safety_wit_18 (programVariables := programVariables)
  proof_of_divide_entail_wit_2 : divide_entail_wit_2 (programVariables := programVariables)
  proof_of_divide_partial_solve_wit_1 : divide_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_divide_partial_solve_wit_2 : divide_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_divide_entail_wit_1 : divide_entail_wit_1 (programVariables := programVariables)
  proof_of_divide_entail_wit_3_1 : divide_entail_wit_3_1 (programVariables := programVariables)
  proof_of_divide_entail_wit_3_2 : divide_entail_wit_3_2 (programVariables := programVariables)
  proof_of_divide_entail_wit_4_1 : divide_entail_wit_4_1 (programVariables := programVariables)
  proof_of_divide_entail_wit_4_2 : divide_entail_wit_4_2 (programVariables := programVariables)
  proof_of_divide_entail_wit_5 : divide_entail_wit_5 (programVariables := programVariables)
  proof_of_divide_entail_wit_6 : divide_entail_wit_6 (programVariables := programVariables)
  proof_of_divide_return_wit_1 : divide_return_wit_1 (programVariables := programVariables)
  proof_of_divide_return_wit_2 : divide_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_goal
