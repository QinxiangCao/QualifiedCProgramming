import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program
import SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program_spec
import SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program
open SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P1017_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def P1017_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) ,
forall (PreH1 : ((-37336) <= n)) (PreH2 : (n <= 37336)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** (intArray.full_shape digits 32)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1017_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((-20) <= base)) (PreH2 : (base <= (-2))) (PreH3 : ((-37336) <= n_2)) (PreH4 : (n_2 <= 37336)) (PreH5 : ((-37336) <= n)) (PreH6 : (n <= 37336)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len < 32)) (PreH9 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH10 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH13 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH14 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1017_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (len ≠ (0 : Int))) (PreH2 : ((-20) <= base)) (PreH3 : (base <= (-2))) (PreH4 : ((-37336) <= n_2)) (PreH5 : (n_2 <= 37336)) (PreH6 : ((-37336) <= n)) (PreH7 : (n <= 37336)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len < 32)) (PreH10 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH11 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH13 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH15 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1017_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (len = (0 : Int))) (PreH2 : ((-20) <= base)) (PreH3 : (base <= (-2))) (PreH4 : ((-37336) <= n_2)) (PreH5 : (n_2 <= 37336)) (PreH6 : ((-37336) <= n)) (PreH7 : (n <= 37336)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len < 32)) (PreH10 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH11 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH13 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH15 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |->_)
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((n_2 ≠ (INT_MIN)) ∨ (base ≠ (-1))) ” &&
  “ (base ≠ (0 : Int)) ”

noncomputable def P1017_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (n_2 ≠ (0 : Int))) (PreH2 : (len ≠ (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |->_)
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((n_2 ≠ (INT_MIN)) ∨ (base ≠ (-1))) ” &&
  “ (base ≠ (0 : Int)) ”

noncomputable def P1017_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (len = (0 : Int))) (PreH2 : ((-20) <= base)) (PreH3 : (base <= (-2))) (PreH4 : ((-37336) <= n_2)) (PreH5 : (n_2 <= 37336)) (PreH6 : ((-37336) <= n)) (PreH7 : (n <= 37336)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len < 32)) (PreH10 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH11 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH13 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH15 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((n_2 ≠ (INT_MIN)) ∨ (base ≠ (-1))) ” &&
  “ (base ≠ (0 : Int)) ”

noncomputable def P1017_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (n_2 ≠ (0 : Int))) (PreH2 : (len ≠ (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((n_2 ≠ (INT_MIN)) ∨ (base ≠ (-1))) ” &&
  “ (base ≠ (0 : Int)) ”

noncomputable def P1017_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (len = (0 : Int))) (PreH2 : ((-20) <= base)) (PreH3 : (base <= (-2))) (PreH4 : ((-37336) <= n_2)) (PreH5 : (n_2 <= 37336)) (PreH6 : ((-37336) <= n)) (PreH7 : (n <= 37336)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len < 32)) (PreH10 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH11 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH13 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH15 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1017_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (n_2 ≠ (0 : Int))) (PreH2 : (len ≠ (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1017_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (((Z.rem n_2 base) - base) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.rem n_2 base) - base)) ”

noncomputable def P1017_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (((Z.rem n_2 base) - base) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.rem n_2 base) - base)) ”

noncomputable def P1017_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (((Z.quot n_2 base) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n_2 base) + 1)) ”
) ∨
(
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (((Z.quot n_2 base) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n_2 base) + 1)) ”
)

noncomputable def P1017_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (((Z.quot n_2 base) + 1) <= INT_MAX) ”

noncomputable def P1017_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((INT_MIN) <= ((Z.quot n_2 base) + 1)) ”

noncomputable def P1017_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1017_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (((Z.quot n_2 base) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n_2 base) + 1)) ”
) ∨
(
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (((Z.quot n_2 base) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n_2 base) + 1)) ”
)

noncomputable def P1017_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (((Z.quot n_2 base) + 1) <= INT_MAX) ”

noncomputable def P1017_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ ((INT_MIN) <= ((Z.quot n_2 base) + 1)) ”

noncomputable def P1017_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full digits 32 contents)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1017_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))
  ** ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (((Z.quot n_2 base) + 1)))
  ** ((( &( "len" ) )) # Int |-> (len))
|--
  “ ((len + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len + 1)) ”

noncomputable def P1017_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))
  ** ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (((Z.quot n_2 base) + 1)))
  ** ((( &( "len" ) )) # Int |-> (len))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1017_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))
  ** ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (((Z.quot n_2 base) + 1)))
  ** ((( &( "len" ) )) # Int |-> (len))
|--
  “ ((len + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len + 1)) ”

noncomputable def P1017_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))
  ** ((( &( "rem" ) )) # Int |-> (((Z.rem n_2 base) - base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (((Z.quot n_2 base) + 1)))
  ** ((( &( "len" ) )) # Int |-> (len))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1017_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))
  ** ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
|--
  “ ((len + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len + 1)) ”

noncomputable def P1017_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))
  ** ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1017_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))
  ** ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
|--
  “ ((len + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len + 1)) ”

noncomputable def P1017_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))
  ** ((( &( "rem" ) )) # Int |-> ((Z.rem n_2 base)))
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> ((Z.quot n_2 base)))
  ** ((( &( "len" ) )) # Int |-> (len))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1017_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (base : Int) (digits : Int) ,
forall (PreH1 : ((-37336) <= n)) (PreH2 : (n <= 37336)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) ,
  (intArray.full_shape digits 32)
|--
  EX contents : (List Int),
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 32) ” &&
  “ (((Z.pow (2) ((0 : Int))) * (NegBaseMagnitude (n))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((0 : Int)) (contents)))) + ((Z.pow (base) ((0 : Int))) * n)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (contents))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (contents))) ” &&
  “ ((n = (0 : Int)) -> ((n = (0 : Int)) ∧ ((0 : Int) <= 1))) ” &&
  “ (((((0 : Int) < (0 : Int)) ∧ (n = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((0 : Int) - 1) contents (0 : Int)) ≠ (0 : Int))) ”
  &&  (intArray.full digits 32 contents)
) ∨
(
forall (n : Int) (base : Int) (digits : Int) ,
forall (PreH1 : ((-37336) <= n)) (PreH2 : (n <= 37336)) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) ,
  (intArray.full_shape digits 32)
|--
  EX contents : (List Int),
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 32) ” &&
  “ (((Z.pow (2) ((0 : Int))) * (NegBaseMagnitude (n))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((0 : Int)) (contents)))) + ((Z.pow (base) ((0 : Int))) * n)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (contents))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (contents))) ” &&
  “ ((n = (0 : Int)) -> ((n = (0 : Int)) ∧ ((0 : Int) <= 1))) ” &&
  “ (((((0 : Int) < (0 : Int)) ∧ (n = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((0 : Int) - 1) contents (0 : Int)) ≠ (0 : Int))) ”
  &&  (intArray.full digits 32 contents)
)

noncomputable def P1017_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))
|--
  EX contents_2 : (List Int),
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= ((Z.quot n_2 base) + 1)) ” &&
  “ (((Z.quot n_2 base) + 1) <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= (len + 1)) ” &&
  “ ((len + 1) < 32) ” &&
  “ (((Z.pow (2) ((len + 1))) * (NegBaseMagnitude (((Z.quot n_2 base) + 1)))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2)))) + ((Z.pow (base) ((len + 1))) * ((Z.quot n_2 base) + 1))) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2))) ” &&
  “ ((n = (0 : Int)) -> ((((Z.quot n_2 base) + 1) = (0 : Int)) ∧ ((len + 1) <= 1))) ” &&
  “ (((((0 : Int) < (len + 1)) ∧ (((Z.quot n_2 base) + 1) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((len + 1) - 1) contents_2 (0 : Int)) ≠ (0 : Int))) ”
  &&  (intArray.full digits 32 contents_2)
) ∨
(
forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ (((((0 : Int) < ((0 : Int) + 1)) ∧ (((Z.quot n_2 base) + 1) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (((0 : Int) + 1) - 1) ((@replace_Znth Int) ((0 : Int)) (((Z.rem n_2 base) - base)) (contents)) (0 : Int)) ≠ (0 : Int))) ” &&
  “ ((n = (0 : Int)) -> ((((Z.quot n_2 base) + 1) = (0 : Int)) ∧ (((0 : Int) + 1) <= 1))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) (((Z.rem n_2 base) - base)) (contents))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) (((Z.rem n_2 base) - base)) (contents))))) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) (((Z.rem n_2 base) - base)) (contents)))))) + ((Z.pow (base) (((0 : Int) + 1))) * ((Z.quot n_2 base) + 1))) = n) ” &&
  “ (((Z.pow (2) (((0 : Int) + 1))) * (NegBaseMagnitude (((Z.quot n_2 base) + 1)))) <= 112008) ” &&
  “ (((Z.quot n_2 base) + 1) <= 37336) ” &&
  “ ((-37336) <= ((Z.quot n_2 base) + 1)) ”
  &&  emp
)

noncomputable def P1017_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((((0 : Int) < ((0 : Int) + 1)) ∧ (((Z.quot n_2 base) + 1) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (((0 : Int) + 1) - 1) ((@replace_Znth Int) ((0 : Int)) (((Z.rem n_2 base) - base)) (contents)) (0 : Int)) ≠ (0 : Int)))

noncomputable def P1017_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((n = (0 : Int)) -> ((((Z.quot n_2 base) + 1) = (0 : Int)) ∧ (((0 : Int) + 1) <= 1)))

noncomputable def P1017_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) (((Z.rem n_2 base) - base)) (contents)))))

noncomputable def P1017_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) (((Z.rem n_2 base) - base)) (contents)))))

noncomputable def P1017_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) (((Z.rem n_2 base) - base)) (contents)))))) + ((Z.pow (base) (((0 : Int) + 1))) * ((Z.quot n_2 base) + 1))) = n)

noncomputable def P1017_entail_wit_2_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((Z.pow (2) (((0 : Int) + 1))) * (NegBaseMagnitude (((Z.quot n_2 base) + 1)))) <= 112008)

noncomputable def P1017_entail_wit_2_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((Z.quot n_2 base) + 1) <= 37336)

noncomputable def P1017_entail_wit_2_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((-37336) <= ((Z.quot n_2 base) + 1))

noncomputable def P1017_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))
|--
  EX contents_2 : (List Int),
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= ((Z.quot n_2 base) + 1)) ” &&
  “ (((Z.quot n_2 base) + 1) <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= (len + 1)) ” &&
  “ ((len + 1) < 32) ” &&
  “ (((Z.pow (2) ((len + 1))) * (NegBaseMagnitude (((Z.quot n_2 base) + 1)))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2)))) + ((Z.pow (base) ((len + 1))) * ((Z.quot n_2 base) + 1))) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2))) ” &&
  “ ((n = (0 : Int)) -> ((((Z.quot n_2 base) + 1) = (0 : Int)) ∧ ((len + 1) <= 1))) ” &&
  “ (((((0 : Int) < (len + 1)) ∧ (((Z.quot n_2 base) + 1) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((len + 1) - 1) contents_2 (0 : Int)) ≠ (0 : Int))) ”
  &&  (intArray.full digits 32 contents_2)
) ∨
(
forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ (((((0 : Int) < (len + 1)) ∧ (((Z.quot n_2 base) + 1) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((len + 1) - 1) ((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)) (0 : Int)) ≠ (0 : Int))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents))))) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))))) + ((Z.pow (base) ((len + 1))) * ((Z.quot n_2 base) + 1))) = n) ” &&
  “ (((Z.pow (2) ((len + 1))) * (NegBaseMagnitude (((Z.quot n_2 base) + 1)))) <= 112008) ” &&
  “ ((len + 1) < 32) ” &&
  “ (((Z.quot n_2 base) + 1) <= 37336) ” &&
  “ ((-37336) <= ((Z.quot n_2 base) + 1)) ”
  &&  emp
)

noncomputable def P1017_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((((0 : Int) < (len + 1)) ∧ (((Z.quot n_2 base) + 1) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((len + 1) - 1) ((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)) (0 : Int)) ≠ (0 : Int)))

noncomputable def P1017_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))))

noncomputable def P1017_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))))

noncomputable def P1017_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) (((Z.rem n_2 base) - base)) (contents)))))) + ((Z.pow (base) ((len + 1))) * ((Z.quot n_2 base) + 1))) = n)

noncomputable def P1017_entail_wit_2_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((Z.pow (2) ((len + 1))) * (NegBaseMagnitude (((Z.quot n_2 base) + 1)))) <= 112008)

noncomputable def P1017_entail_wit_2_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((len + 1) < 32)

noncomputable def P1017_entail_wit_2_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((Z.quot n_2 base) + 1) <= 37336)

noncomputable def P1017_entail_wit_2_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((-37336) <= ((Z.quot n_2 base) + 1))

noncomputable def P1017_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))
|--
  EX contents_2 : (List Int),
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= (Z.quot n_2 base)) ” &&
  “ ((Z.quot n_2 base) <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= (len + 1)) ” &&
  “ ((len + 1) < 32) ” &&
  “ (((Z.pow (2) ((len + 1))) * (NegBaseMagnitude ((Z.quot n_2 base)))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2)))) + ((Z.pow (base) ((len + 1))) * (Z.quot n_2 base))) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2))) ” &&
  “ ((n = (0 : Int)) -> (((Z.quot n_2 base) = (0 : Int)) ∧ ((len + 1) <= 1))) ” &&
  “ (((((0 : Int) < (len + 1)) ∧ ((Z.quot n_2 base) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((len + 1) - 1) contents_2 (0 : Int)) ≠ (0 : Int))) ”
  &&  (intArray.full digits 32 contents_2)
) ∨
(
forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ (((((0 : Int) < ((0 : Int) + 1)) ∧ ((Z.quot n_2 base) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (((0 : Int) + 1) - 1) ((@replace_Znth Int) ((0 : Int)) ((Z.rem n_2 base)) (contents)) (0 : Int)) ≠ (0 : Int))) ” &&
  “ ((n = (0 : Int)) -> (((Z.quot n_2 base) = (0 : Int)) ∧ (((0 : Int) + 1) <= 1))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) ((Z.rem n_2 base)) (contents))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) ((Z.rem n_2 base)) (contents))))) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) ((Z.rem n_2 base)) (contents)))))) + ((Z.pow (base) (((0 : Int) + 1))) * (Z.quot n_2 base))) = n) ” &&
  “ (((Z.pow (2) (((0 : Int) + 1))) * (NegBaseMagnitude ((Z.quot n_2 base)))) <= 112008) ” &&
  “ ((Z.quot n_2 base) <= 37336) ” &&
  “ ((-37336) <= (Z.quot n_2 base)) ”
  &&  emp
)

noncomputable def P1017_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((((0 : Int) < ((0 : Int) + 1)) ∧ ((Z.quot n_2 base) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (((0 : Int) + 1) - 1) ((@replace_Znth Int) ((0 : Int)) ((Z.rem n_2 base)) (contents)) (0 : Int)) ≠ (0 : Int)))

noncomputable def P1017_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((n = (0 : Int)) -> (((Z.quot n_2 base) = (0 : Int)) ∧ (((0 : Int) + 1) <= 1)))

noncomputable def P1017_entail_wit_2_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) ((Z.rem n_2 base)) (contents)))))

noncomputable def P1017_entail_wit_2_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) ((Z.rem n_2 base)) (contents)))))

noncomputable def P1017_entail_wit_2_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (((@replace_Znth Int) ((0 : Int)) ((Z.rem n_2 base)) (contents)))))) + ((Z.pow (base) (((0 : Int) + 1))) * (Z.quot n_2 base))) = n)

noncomputable def P1017_entail_wit_2_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((Z.pow (2) (((0 : Int) + 1))) * (NegBaseMagnitude ((Z.quot n_2 base)))) <= 112008)

noncomputable def P1017_entail_wit_2_3_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((Z.quot n_2 base) <= 37336)

noncomputable def P1017_entail_wit_2_3_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((-37336) <= (Z.quot n_2 base))

noncomputable def P1017_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 ((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))
|--
  EX contents_2 : (List Int),
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= (Z.quot n_2 base)) ” &&
  “ ((Z.quot n_2 base) <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= (len + 1)) ” &&
  “ ((len + 1) < 32) ” &&
  “ (((Z.pow (2) ((len + 1))) * (NegBaseMagnitude ((Z.quot n_2 base)))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2)))) + ((Z.pow (base) ((len + 1))) * (Z.quot n_2 base))) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((len + 1)) (contents_2))) ” &&
  “ ((n = (0 : Int)) -> (((Z.quot n_2 base) = (0 : Int)) ∧ ((len + 1) <= 1))) ” &&
  “ (((((0 : Int) < (len + 1)) ∧ ((Z.quot n_2 base) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((len + 1) - 1) contents_2 (0 : Int)) ≠ (0 : Int))) ”
  &&  (intArray.full digits 32 contents_2)
) ∨
(
forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ (((((0 : Int) < (len + 1)) ∧ ((Z.quot n_2 base) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((len + 1) - 1) ((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)) (0 : Int)) ≠ (0 : Int))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents))))) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))))) + ((Z.pow (base) ((len + 1))) * (Z.quot n_2 base))) = n) ” &&
  “ (((Z.pow (2) ((len + 1))) * (NegBaseMagnitude ((Z.quot n_2 base)))) <= 112008) ” &&
  “ ((len + 1) < 32) ” &&
  “ ((Z.quot n_2 base) <= 37336) ” &&
  “ ((-37336) <= (Z.quot n_2 base)) ”
  &&  emp
)

noncomputable def P1017_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((((0 : Int) < (len + 1)) ∧ ((Z.quot n_2 base) = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth ((len + 1) - 1) ((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)) (0 : Int)) ≠ (0 : Int)))

noncomputable def P1017_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))))

noncomputable def P1017_entail_wit_2_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))))

noncomputable def P1017_entail_wit_2_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) ((len + 1)) (((@replace_Znth Int) (len) ((Z.rem n_2 base)) (contents)))))) + ((Z.pow (base) ((len + 1))) * (Z.quot n_2 base))) = n)

noncomputable def P1017_entail_wit_2_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (((Z.pow (2) ((len + 1))) * (NegBaseMagnitude ((Z.quot n_2 base)))) <= 112008)

noncomputable def P1017_entail_wit_2_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((len + 1) < 32)

noncomputable def P1017_entail_wit_2_4_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((Z.quot n_2 base) <= 37336)

noncomputable def P1017_entail_wit_2_4_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  ((-37336) <= (Z.quot n_2 base))

noncomputable def P1017_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (n_2 = (0 : Int))) (PreH2 : (len ≠ (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 contents)
|--
  EX contents_2 : (List Int),
  “ (NegativeBaseRepresentation n base ((@sublist Int) ((0 : Int)) (len) (contents_2))) ”
  &&  (intArray.full digits 32 contents_2)
) ∨
(
forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (n_2 = (0 : Int))) (PreH2 : (len ≠ (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ (NegativeBaseRepresentation n base ((@sublist Int) ((0 : Int)) (len) (contents))) ”
  &&  emp
)

noncomputable def P1017_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : (n_2 = (0 : Int))) (PreH2 : (len ≠ (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (NegativeBaseRepresentation n base ((@sublist Int) ((0 : Int)) (len) (contents)))

noncomputable def P1017_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 contents)
|--
  “ ((Z.rem n_2 base) < (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= n_2) ” &&
  “ (n_2 <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len < 32) ” &&
  “ (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents))) ” &&
  “ ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1))) ” &&
  “ (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int))) ”
  &&  (((digits + (len * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i digits len (0 : Int) 32 contents)

noncomputable def P1017_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) < (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 contents)
|--
  “ ((Z.rem n_2 base) < (0 : Int)) ” &&
  “ (n_2 ≠ (0 : Int)) ” &&
  “ (len ≠ (0 : Int)) ” &&
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= n_2) ” &&
  “ (n_2 <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len < 32) ” &&
  “ (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents))) ” &&
  “ ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1))) ” &&
  “ (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int))) ”
  &&  (((digits + (len * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i digits len (0 : Int) 32 contents)

noncomputable def P1017_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (len = (0 : Int))) (PreH3 : ((-20) <= base)) (PreH4 : (base <= (-2))) (PreH5 : ((-37336) <= n_2)) (PreH6 : (n_2 <= 37336)) (PreH7 : ((-37336) <= n)) (PreH8 : (n <= 37336)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len < 32)) (PreH11 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH12 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH16 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 contents)
|--
  “ ((Z.rem n_2 base) >= (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= n_2) ” &&
  “ (n_2 <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len < 32) ” &&
  “ (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents))) ” &&
  “ ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1))) ” &&
  “ (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int))) ”
  &&  (((digits + (len * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i digits len (0 : Int) 32 contents)

noncomputable def P1017_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (base : Int) (digits : Int) (contents : (List Int)) (n_2 : Int) (len : Int) ,
forall (PreH1 : ((Z.rem n_2 base) >= (0 : Int))) (PreH2 : (n_2 ≠ (0 : Int))) (PreH3 : (len ≠ (0 : Int))) (PreH4 : ((-20) <= base)) (PreH5 : (base <= (-2))) (PreH6 : ((-37336) <= n_2)) (PreH7 : (n_2 <= 37336)) (PreH8 : ((-37336) <= n)) (PreH9 : (n <= 37336)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len < 32)) (PreH12 : (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008)) (PreH13 : (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH15 : ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents)))) (PreH16 : ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1)))) (PreH17 : (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int)))) ,
  (intArray.full digits 32 contents)
|--
  “ ((Z.rem n_2 base) >= (0 : Int)) ” &&
  “ (n_2 ≠ (0 : Int)) ” &&
  “ (len ≠ (0 : Int)) ” &&
  “ ((-20) <= base) ” &&
  “ (base <= (-2)) ” &&
  “ ((-37336) <= n_2) ” &&
  “ (n_2 <= 37336) ” &&
  “ ((-37336) <= n) ” &&
  “ (n <= 37336) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len < 32) ” &&
  “ (((Z.pow (2) (len)) * (NegBaseMagnitude (n_2))) <= 112008) ” &&
  “ (((NegBaseValue (base) (((@sublist Int) ((0 : Int)) (len) (contents)))) + ((Z.pow (base) (len)) * n_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (len) (contents))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) ((-base))) ((@sublist Int) ((0 : Int)) (len) (contents))) ” &&
  “ ((n = (0 : Int)) -> ((n_2 = (0 : Int)) ∧ (len <= 1))) ” &&
  “ (((((0 : Int) < len) ∧ (n_2 = (0 : Int))) ∧ (n ≠ (0 : Int))) -> ((Znth (len - 1) contents (0 : Int)) ≠ (0 : Int))) ”
  &&  (((digits + (len * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i digits len (0 : Int) 32 contents)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_P1017_safety_wit_1 : P1017_safety_wit_1 (programVariables := programVariables)
  proof_of_P1017_safety_wit_2 : P1017_safety_wit_2 (programVariables := programVariables)
  proof_of_P1017_safety_wit_3 : P1017_safety_wit_3 (programVariables := programVariables)
  proof_of_P1017_safety_wit_4 : P1017_safety_wit_4 (programVariables := programVariables)
  proof_of_P1017_safety_wit_5 : P1017_safety_wit_5 (programVariables := programVariables)
  proof_of_P1017_safety_wit_6 : P1017_safety_wit_6 (programVariables := programVariables)
  proof_of_P1017_safety_wit_7 : P1017_safety_wit_7 (programVariables := programVariables)
  proof_of_P1017_safety_wit_8 : P1017_safety_wit_8 (programVariables := programVariables)
  proof_of_P1017_safety_wit_9 : P1017_safety_wit_9 (programVariables := programVariables)
  proof_of_P1017_safety_wit_10 : P1017_safety_wit_10 (programVariables := programVariables)
  proof_of_P1017_safety_wit_11 : P1017_safety_wit_11 (programVariables := programVariables)
  proof_of_P1017_safety_wit_13 : P1017_safety_wit_13 (programVariables := programVariables)
  proof_of_P1017_safety_wit_15 : P1017_safety_wit_15 (programVariables := programVariables)
  proof_of_P1017_safety_wit_16 : P1017_safety_wit_16 (programVariables := programVariables)
  proof_of_P1017_safety_wit_17 : P1017_safety_wit_17 (programVariables := programVariables)
  proof_of_P1017_safety_wit_18 : P1017_safety_wit_18 (programVariables := programVariables)
  proof_of_P1017_safety_wit_19 : P1017_safety_wit_19 (programVariables := programVariables)
  proof_of_P1017_safety_wit_20 : P1017_safety_wit_20 (programVariables := programVariables)
  proof_of_P1017_safety_wit_21 : P1017_safety_wit_21 (programVariables := programVariables)
  proof_of_P1017_safety_wit_22 : P1017_safety_wit_22 (programVariables := programVariables)
  proof_of_P1017_safety_wit_23 : P1017_safety_wit_23 (programVariables := programVariables)
  proof_of_P1017_partial_solve_wit_1 : P1017_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_P1017_partial_solve_wit_2 : P1017_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_P1017_partial_solve_wit_3 : P1017_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_P1017_partial_solve_wit_4 : P1017_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_P1017_safety_wit_12 : P1017_safety_wit_12 (programVariables := programVariables)
  proof_of_P1017_safety_wit_14 : P1017_safety_wit_14 (programVariables := programVariables)
  proof_of_P1017_entail_wit_1 : P1017_entail_wit_1 (programVariables := programVariables)
  proof_of_P1017_entail_wit_2_1 : P1017_entail_wit_2_1 (programVariables := programVariables)
  proof_of_P1017_entail_wit_2_2 : P1017_entail_wit_2_2 (programVariables := programVariables)
  proof_of_P1017_entail_wit_2_3 : P1017_entail_wit_2_3 (programVariables := programVariables)
  proof_of_P1017_entail_wit_2_4 : P1017_entail_wit_2_4 (programVariables := programVariables)
  proof_of_P1017_return_wit_1 : P1017_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_goal
