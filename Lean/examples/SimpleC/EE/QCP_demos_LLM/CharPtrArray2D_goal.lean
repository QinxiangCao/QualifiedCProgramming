import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program
import SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance CharPtrArray2D_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def check_dict_case_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) ,
forall (PreH1 : ((0 : Int) <= dict_size)) (PreH2 : (dict_size <= 100)) (PreH3 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH5 : forall (k : Int), forall (i : Int), ((((((0 : Int) <= k) ∧ (k < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "isupper" ) )) # Int |->_)
  ** ((( &( "islower" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** (charPtrArray2.full keys dict_size rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) ,
forall (PreH1 : ((0 : Int) <= dict_size)) (PreH2 : (dict_size <= 100)) (PreH3 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH5 : forall (k : Int), forall (i : Int), ((((((0 : Int) <= k) ∧ (k < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "islower" ) )) # Int |->_)
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** (charPtrArray2.full keys dict_size rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) ,
forall (PreH1 : ((0 : Int) <= dict_size)) (PreH2 : (dict_size <= 100)) (PreH3 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH5 : forall (k : Int), forall (i : Int), ((((((0 : Int) <= k) ∧ (k < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "isupper" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "islower" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** (charPtrArray2.full keys dict_size rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) ,
forall (PreH1 : (dict_size = (0 : Int))) (PreH2 : ((0 : Int) <= dict_size)) (PreH3 : (dict_size <= 100)) (PreH4 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH6 : forall (k : Int), forall (i : Int), ((((((0 : Int) <= k) ∧ (k < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "isupper" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "islower" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** (charPtrArray2.full keys dict_size rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) ,
forall (PreH1 : (dict_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= dict_size)) (PreH3 : (dict_size <= 100)) (PreH4 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH6 : forall (k : Int), forall (i : Int), ((((((0 : Int) <= k) ∧ (k < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "isupper" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "islower" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** (charPtrArray2.full keys dict_size rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k < dict_size)) (PreH3 : ((0 : Int) <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH7 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH8 : ((0 : Int) <= islower)) (PreH9 : (islower <= 1)) (PreH10 : ((0 : Int) <= isupper)) (PreH11 : (isupper <= 1)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k < dict_size)) (PreH5 : ((0 : Int) <= dict_size)) (PreH6 : (dict_size <= 100)) (PreH7 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH9 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH10 : ((0 : Int) <= islower)) (PreH11 : (islower <= 1)) (PreH12 : ((0 : Int) <= isupper)) (PreH13 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < dict_size)) (PreH6 : ((0 : Int) <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH10 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH11 : ((0 : Int) <= islower)) (PreH12 : (islower <= 1)) (PreH13 : ((0 : Int) <= isupper)) (PreH14 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (65 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 65) ”

noncomputable def check_dict_case_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < dict_size)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((0 : Int) <= islower)) (PreH13 : (islower <= 1)) (PreH14 : ((0 : Int) <= isupper)) (PreH15 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (90 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 90) ”

noncomputable def check_dict_case_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < dict_size)) (PreH8 : ((0 : Int) <= dict_size)) (PreH9 : (dict_size <= 100)) (PreH10 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH12 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH13 : ((0 : Int) <= islower)) (PreH14 : (islower <= 1)) (PreH15 : ((0 : Int) <= isupper)) (PreH16 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def check_dict_case_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < dict_size)) (PreH8 : ((0 : Int) <= dict_size)) (PreH9 : (dict_size <= 100)) (PreH10 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH12 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH13 : ((0 : Int) <= islower)) (PreH14 : (islower <= 1)) (PreH15 : ((0 : Int) <= isupper)) (PreH16 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (122 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 122) ”

noncomputable def check_dict_case_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (122 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 122) ”

noncomputable def check_dict_case_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ False ”

noncomputable def check_dict_case_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < dict_size)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((0 : Int) <= islower)) (PreH13 : (islower <= 1)) (PreH14 : ((0 : Int) <= isupper)) (PreH15 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (65 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 65) ”

noncomputable def check_dict_case_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (65 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 65) ”

noncomputable def check_dict_case_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < dict_size)) (PreH11 : ((0 : Int) <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH15 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH16 : ((0 : Int) <= islower)) (PreH17 : (islower <= 1)) (PreH18 : ((0 : Int) <= isupper)) (PreH19 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ False ”

noncomputable def check_dict_case_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ False ”

noncomputable def check_dict_case_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (90 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 90) ”

noncomputable def check_dict_case_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < dict_size)) (PreH11 : ((0 : Int) <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH15 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH16 : ((0 : Int) <= islower)) (PreH17 : (islower <= 1)) (PreH18 : ((0 : Int) <= isupper)) (PreH19 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (90 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 90) ”

noncomputable def check_dict_case_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < dict_size)) (PreH11 : ((0 : Int) <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH15 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH16 : ((0 : Int) <= islower)) (PreH17 : (islower <= 1)) (PreH18 : ((0 : Int) <= isupper)) (PreH19 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ False ”

noncomputable def check_dict_case_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < dict_size)) (PreH12 : ((0 : Int) <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH16 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH17 : ((0 : Int) <= islower)) (PreH18 : (islower <= 1)) (PreH19 : ((0 : Int) <= isupper)) (PreH20 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ False ”

noncomputable def check_dict_case_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < dict_size)) (PreH11 : ((0 : Int) <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH15 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH16 : ((0 : Int) <= islower)) (PreH17 : (islower <= 1)) (PreH18 : ((0 : Int) <= isupper)) (PreH19 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_dict_case_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < dict_size)) (PreH11 : ((0 : Int) <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH15 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH16 : ((0 : Int) <= islower)) (PreH17 : (islower <= 1)) (PreH18 : ((0 : Int) <= isupper)) (PreH19 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def check_dict_case_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < dict_size)) (PreH12 : ((0 : Int) <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH16 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH17 : ((0 : Int) <= islower)) (PreH18 : (islower <= 1)) (PreH19 : ((0 : Int) <= isupper)) (PreH20 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def check_dict_case_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < dict_size)) (PreH12 : ((0 : Int) <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH16 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH17 : ((0 : Int) <= islower)) (PreH18 : (islower <= 1)) (PreH19 : ((0 : Int) <= isupper)) (PreH20 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ False ”

noncomputable def check_dict_case_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ False ”

noncomputable def check_dict_case_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (122 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 122) ”

noncomputable def check_dict_case_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k < dict_size)) (PreH14 : ((0 : Int) <= dict_size)) (PreH15 : (dict_size <= 100)) (PreH16 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH18 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH19 : ((0 : Int) <= islower)) (PreH20 : (islower <= 1)) (PreH21 : ((0 : Int) <= isupper)) (PreH22 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ False ”

noncomputable def check_dict_case_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k < dict_size)) (PreH14 : ((0 : Int) <= dict_size)) (PreH15 : (dict_size <= 100)) (PreH16 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH18 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH19 : ((0 : Int) <= islower)) (PreH20 : (islower <= 1)) (PreH21 : ((0 : Int) <= isupper)) (PreH22 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_dict_case_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < dict_size)) (PreH12 : ((0 : Int) <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH16 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH17 : ((0 : Int) <= islower)) (PreH18 : (islower <= 1)) (PreH19 : ((0 : Int) <= isupper)) (PreH20 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((1 + islower) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1 + islower)) ”

noncomputable def check_dict_case_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k < dict_size)) (PreH14 : ((0 : Int) <= dict_size)) (PreH15 : (dict_size <= 100)) (PreH16 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH18 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH19 : ((0 : Int) <= islower)) (PreH20 : (islower <= 1)) (PreH21 : ((0 : Int) <= isupper)) (PreH22 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (1))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((isupper + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (isupper + 1)) ”

noncomputable def check_dict_case_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k < dict_size)) (PreH14 : ((0 : Int) <= dict_size)) (PreH15 : (dict_size <= 100)) (PreH16 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH18 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH19 : ((0 : Int) <= islower)) (PreH20 : (islower <= 1)) (PreH21 : ((0 : Int) <= isupper)) (PreH22 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (1))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def check_dict_case_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < dict_size)) (PreH12 : ((0 : Int) <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH16 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH17 : ((0 : Int) <= islower)) (PreH18 : (islower <= 1)) (PreH19 : ((0 : Int) <= isupper)) (PreH20 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def check_dict_case_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) = 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (1))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) = 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_dict_case_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (1))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (1))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

noncomputable def check_dict_case_safety_wit_39_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (1))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((i + 1) <= INT_MAX) ”

noncomputable def check_dict_case_safety_wit_39_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (1))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def check_dict_case_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (1))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_dict_case_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

noncomputable def check_dict_case_safety_wit_41_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((i + 1) <= INT_MAX) ”

noncomputable def check_dict_case_safety_wit_41_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def check_dict_case_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "key" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (1))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_dict_case_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k < dict_size)) (PreH3 : ((0 : Int) <= islower)) (PreH4 : (islower <= 1)) (PreH5 : ((0 : Int) <= isupper)) (PreH6 : (isupper <= 1)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** (charPtrArray2.full keys dict_size rows)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def check_dict_case_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k < dict_size)) (PreH3 : ((0 : Int) <= islower)) (PreH4 : (islower <= 1)) (PreH5 : ((0 : Int) <= isupper)) (PreH6 : (isupper <= 1)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** (charPtrArray2.full keys dict_size rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_dict_case_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : (k >= dict_size)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= dict_size)) (PreH4 : ((0 : Int) <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH8 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH9 : ((0 : Int) <= islower)) (PreH10 : (islower <= 1)) (PreH11 : ((0 : Int) <= isupper)) (PreH12 : (isupper <= 1)) ,
  ((( &( "dict_size" ) )) # Int |-> (dict_size))
  ** ((( &( "keys" ) )) # Ptr |-> (keys))
  ** ((( &( "islower" ) )) # Int |-> (islower))
  ** ((( &( "isupper" ) )) # Int |-> (isupper))
  ** (charPtrArray2.full keys dict_size rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_dict_case_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) ,
forall (PreH1 : (dict_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= dict_size)) (PreH3 : (dict_size <= 100)) (PreH4 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH6 : forall (k : Int), forall (i : Int), ((((((0 : Int) <= k) ∧ (k < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  (charPtrArray2.full keys dict_size rows)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ”
  &&  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : (k < dict_size)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= dict_size)) (PreH4 : ((0 : Int) <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH8 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH9 : ((0 : Int) <= islower)) (PreH10 : (islower <= 1)) (PreH11 : ((0 : Int) <= isupper)) (PreH12 : (isupper <= 1)) ,
  (charPtrArray2.full keys dict_size rows)
|--
  EX row_ptr : Int,
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
) ∨
(
forall (rows : (List (List Int))) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < dict_size)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= dict_size)) (PreH4 : ((0 : Int) <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH8 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH9 : ((0 : Int) <= islower)) (PreH10 : (islower <= 1)) (PreH11 : ((0 : Int) <= isupper)) (PreH12 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) ((Znth k rows __default))) (Znth k rows __default))
|--
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
)

noncomputable def check_dict_case_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < dict_size)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= dict_size)) (PreH4 : ((0 : Int) <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH8 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH9 : ((0 : Int) <= islower)) (PreH10 : (islower <= 1)) (PreH11 : ((0 : Int) <= isupper)) (PreH12 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) ((Znth k rows __default))) (Znth k rows __default))
|--
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))

noncomputable def check_dict_case_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k < dict_size)) (PreH3 : ((0 : Int) <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH7 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH8 : ((0 : Int) <= islower)) (PreH9 : (islower <= 1)) (PreH10 : ((0 : Int) <= isupper)) (PreH11 : (isupper <= 1)) ,
  (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
|--
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))

noncomputable def check_dict_case_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k < dict_size)) (PreH3 : ((0 : Int) <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH7 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH8 : ((0 : Int) <= islower)) (PreH9 : (islower <= 1)) (PreH10 : ((0 : Int) <= isupper)) (PreH11 : (isupper <= 1)) ,
  (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
) ∨
(
forall (rows : (List (List Int))) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k < dict_size)) (PreH3 : ((0 : Int) <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH7 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH8 : ((0 : Int) <= islower)) (PreH9 : (islower <= 1)) (PreH10 : ((0 : Int) <= isupper)) (PreH11 : (isupper <= 1)) ,
  TT && emp 
|--
  “ ((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def check_dict_case_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k < dict_size)) (PreH3 : ((0 : Int) <= dict_size)) (PreH4 : (dict_size <= 100)) (PreH5 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH7 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH8 : ((0 : Int) <= islower)) (PreH9 : (islower <= 1)) (PreH10 : ((0 : Int) <= isupper)) (PreH11 : (isupper <= 1)) ,
  ((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))

noncomputable def check_dict_case_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
) ∨
(
forall (rows : (List (List Int))) (dict_size : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  TT && emp 
|--
  “ ((i + 1) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def check_dict_case_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (dict_size : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  ((i + 1) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))

noncomputable def check_dict_case_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ”
  &&  (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
) ∨
(
forall (rows : (List (List Int))) (dict_size : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  TT && emp 
|--
  “ ((i + 1) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def check_dict_case_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (dict_size : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) ≠ 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  ((i + 1) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))

noncomputable def check_dict_case_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < dict_size)) (PreH6 : ((0 : Int) <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH10 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH11 : ((0 : Int) <= islower)) (PreH12 : (islower <= 1)) (PreH13 : ((0 : Int) <= isupper)) (PreH14 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ”
  &&  (charPtrArray2.full keys dict_size rows)
) ∨
(
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < dict_size)) (PreH6 : ((0 : Int) <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH10 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH11 : ((0 : Int) <= islower)) (PreH12 : (islower <= 1)) (PreH13 : ((0 : Int) <= isupper)) (PreH14 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
)

noncomputable def check_dict_case_entail_wit_6_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < dict_size)) (PreH6 : ((0 : Int) <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH10 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH11 : ((0 : Int) <= islower)) (PreH12 : (islower <= 1)) (PreH13 : ((0 : Int) <= isupper)) (PreH14 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k < dict_size)) (PreH3 : ((0 : Int) <= islower)) (PreH4 : (islower <= 1)) (PreH5 : ((0 : Int) <= isupper)) (PreH6 : (isupper <= 1)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  (charPtrArray2.full keys dict_size rows)
|--
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : (k >= dict_size)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= dict_size)) (PreH4 : ((0 : Int) <= dict_size)) (PreH5 : (dict_size <= 100)) (PreH6 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH8 : forall (r : Int), forall (i : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH9 : ((0 : Int) <= islower)) (PreH10 : (islower <= 1)) (PreH11 : ((0 : Int) <= isupper)) (PreH12 : (isupper <= 1)) ,
  (charPtrArray2.full keys dict_size rows)
|--
  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) = 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
) ∨
(
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) = 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
)

noncomputable def check_dict_case_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((isupper + 1) = 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH9 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH10 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < dict_size)) (PreH15 : ((0 : Int) <= dict_size)) (PreH16 : (dict_size <= 100)) (PreH17 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH19 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH20 : ((0 : Int) <= islower)) (PreH21 : (islower <= 1)) (PreH22 : ((0 : Int) <= isupper)) (PreH23 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) = 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
) ∨
(
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) = 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
)

noncomputable def check_dict_case_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((1 + islower) = 2)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
) ∨
(
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
)

noncomputable def check_dict_case_return_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < dict_size)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((0 : Int) <= islower)) (PreH13 : (islower <= 1)) (PreH14 : ((0 : Int) <= isupper)) (PreH15 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
) ∨
(
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < dict_size)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((0 : Int) <= islower)) (PreH13 : (islower <= 1)) (PreH14 : ((0 : Int) <= isupper)) (PreH15 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
)

noncomputable def check_dict_case_return_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) < 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < dict_size)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((0 : Int) <= islower)) (PreH13 : (islower <= 1)) (PreH14 : ((0 : Int) <= isupper)) (PreH15 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
) ∨
(
forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)
)

noncomputable def check_dict_case_return_wit_6_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_return_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) ,
forall (PreH1 : (dict_size = (0 : Int))) (PreH2 : ((0 : Int) <= dict_size)) (PreH3 : (dict_size <= 100)) (PreH4 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH6 : forall (k : Int), forall (i : Int), ((((((0 : Int) <= k) ∧ (k < dict_size)) ∧ ((0 : Int) <= i)) ∧ (i < (((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) ,
  (charPtrArray2.full keys dict_size rows)
|--
  (charPtrArray2.full keys dict_size rows)

noncomputable def check_dict_case_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k < dict_size)) (PreH5 : ((0 : Int) <= dict_size)) (PreH6 : (dict_size <= 100)) (PreH7 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH9 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH10 : ((0 : Int) <= islower)) (PreH11 : (islower <= 1)) (PreH12 : ((0 : Int) <= isupper)) (PreH13 : (isupper <= 1)) ,
  (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k < dict_size)) (PreH6 : ((0 : Int) <= dict_size)) (PreH7 : (dict_size <= 100)) (PreH8 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH10 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH11 : ((0 : Int) <= islower)) (PreH12 : (islower <= 1)) (PreH13 : ((0 : Int) <= isupper)) (PreH14 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < dict_size)) (PreH7 : ((0 : Int) <= dict_size)) (PreH8 : (dict_size <= 100)) (PreH9 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH11 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH12 : ((0 : Int) <= islower)) (PreH13 : (islower <= 1)) (PreH14 : ((0 : Int) <= isupper)) (PreH15 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < dict_size)) (PreH8 : ((0 : Int) <= dict_size)) (PreH9 : (dict_size <= 100)) (PreH10 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH12 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH13 : ((0 : Int) <= islower)) (PreH14 : (islower <= 1)) (PreH15 : ((0 : Int) <= isupper)) (PreH16 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < dict_size)) (PreH8 : ((0 : Int) <= dict_size)) (PreH9 : (dict_size <= 100)) (PreH10 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH12 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH13 : ((0 : Int) <= islower)) (PreH14 : (islower <= 1)) (PreH15 : ((0 : Int) <= isupper)) (PreH16 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < dict_size)) (PreH9 : ((0 : Int) <= dict_size)) (PreH10 : (dict_size <= 100)) (PreH11 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH13 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH14 : ((0 : Int) <= islower)) (PreH15 : (islower <= 1)) (PreH16 : ((0 : Int) <= isupper)) (PreH17 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < dict_size)) (PreH10 : ((0 : Int) <= dict_size)) (PreH11 : (dict_size <= 100)) (PreH12 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH14 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH15 : ((0 : Int) <= islower)) (PreH16 : (islower <= 1)) (PreH17 : ((0 : Int) <= isupper)) (PreH18 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < dict_size)) (PreH11 : ((0 : Int) <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH15 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH16 : ((0 : Int) <= islower)) (PreH17 : (islower <= 1)) (PreH18 : ((0 : Int) <= isupper)) (PreH19 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < dict_size)) (PreH11 : ((0 : Int) <= dict_size)) (PreH12 : (dict_size <= 100)) (PreH13 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH15 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH16 : ((0 : Int) <= islower)) (PreH17 : (islower <= 1)) (PreH18 : ((0 : Int) <= isupper)) (PreH19 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < dict_size)) (PreH12 : ((0 : Int) <= dict_size)) (PreH13 : (dict_size <= 100)) (PreH14 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH16 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH17 : ((0 : Int) <= islower)) (PreH18 : (islower <= 1)) (PreH19 : ((0 : Int) <= isupper)) (PreH20 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def check_dict_case_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (keys : Int) (dict_size : Int) (row_ptr : Int) (i : Int) (k : Int) (islower : Int) (isupper : Int) ,
forall (PreH1 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH2 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH3 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH4 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122)) (PreH5 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97)) (PreH6 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90)) (PreH7 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65)) (PreH8 : ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < dict_size)) (PreH13 : ((0 : Int) <= dict_size)) (PreH14 : (dict_size <= 100)) (PreH15 : (((@Zlength (List Int)) (rows)) = dict_size)) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int))))) (PreH17 : forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int)))) (PreH18 : ((0 : Int) <= islower)) (PreH19 : (islower <= 1)) (PreH20 : ((0 : Int) <= isupper)) (PreH21 : (isupper <= 1)) ,
  (charArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) <= 122) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 97) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) > 90) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) >= 65) ” &&
  “ ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < dict_size) ” &&
  “ ((0 : Int) <= dict_size) ” &&
  “ (dict_size <= 100) ” &&
  “ (((@Zlength (List Int)) (rows)) = dict_size) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < dict_size)) -> ((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) <= 100)) ∧ (((@Znth Int) ((((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1)) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) = (0 : Int)))) ” &&
  “ forall (r : Int), forall (i0 : Int), ((((((0 : Int) <= r) ∧ (r < dict_size)) ∧ ((0 : Int) <= i0)) ∧ (i0 < (((@Zlength Int) (((@Znth (List Int)) (r) (rows) ((@List.nil Int))))) - 1))) -> (((@Znth Int) (i0) (((@Znth (List Int)) (r) (rows) ((@List.nil Int)))) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= islower) ” &&
  “ (islower <= 1) ” &&
  “ ((0 : Int) <= isupper) ” &&
  “ (isupper <= 1) ”
  &&  (((row_ptr + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@Znth (List Int)) (k) (rows) ((@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i row_ptr i (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (k) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (k) (rows) ((@List.nil Int))))
  ** (charPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** (((keys + (k * sizeof(PTR)))) # Ptr |-> (row_ptr))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_check_dict_case_safety_wit_1 : check_dict_case_safety_wit_1 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_2 : check_dict_case_safety_wit_2 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_3 : check_dict_case_safety_wit_3 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_4 : check_dict_case_safety_wit_4 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_5 : check_dict_case_safety_wit_5 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_6 : check_dict_case_safety_wit_6 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_7 : check_dict_case_safety_wit_7 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_8 : check_dict_case_safety_wit_8 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_9 : check_dict_case_safety_wit_9 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_10 : check_dict_case_safety_wit_10 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_11 : check_dict_case_safety_wit_11 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_12 : check_dict_case_safety_wit_12 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_13 : check_dict_case_safety_wit_13 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_14 : check_dict_case_safety_wit_14 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_15 : check_dict_case_safety_wit_15 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_16 : check_dict_case_safety_wit_16 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_17 : check_dict_case_safety_wit_17 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_18 : check_dict_case_safety_wit_18 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_19 : check_dict_case_safety_wit_19 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_20 : check_dict_case_safety_wit_20 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_21 : check_dict_case_safety_wit_21 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_22 : check_dict_case_safety_wit_22 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_23 : check_dict_case_safety_wit_23 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_24 : check_dict_case_safety_wit_24 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_25 : check_dict_case_safety_wit_25 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_26 : check_dict_case_safety_wit_26 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_27 : check_dict_case_safety_wit_27 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_28 : check_dict_case_safety_wit_28 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_29 : check_dict_case_safety_wit_29 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_30 : check_dict_case_safety_wit_30 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_31 : check_dict_case_safety_wit_31 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_32 : check_dict_case_safety_wit_32 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_33 : check_dict_case_safety_wit_33 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_34 : check_dict_case_safety_wit_34 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_35 : check_dict_case_safety_wit_35 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_36 : check_dict_case_safety_wit_36 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_37 : check_dict_case_safety_wit_37 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_38 : check_dict_case_safety_wit_38 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_40 : check_dict_case_safety_wit_40 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_42 : check_dict_case_safety_wit_42 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_43 : check_dict_case_safety_wit_43 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_44 : check_dict_case_safety_wit_44 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_45 : check_dict_case_safety_wit_45 (programVariables := programVariables)
  proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1 (programVariables := programVariables)
  proof_of_check_dict_case_entail_wit_3 : check_dict_case_entail_wit_3 (programVariables := programVariables)
  proof_of_check_dict_case_entail_wit_7 : check_dict_case_entail_wit_7 (programVariables := programVariables)
  proof_of_check_dict_case_return_wit_1 : check_dict_case_return_wit_1 (programVariables := programVariables)
  proof_of_check_dict_case_return_wit_7 : check_dict_case_return_wit_7 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_1 : check_dict_case_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_2 : check_dict_case_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_3 : check_dict_case_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_4 : check_dict_case_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_5 : check_dict_case_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_6 : check_dict_case_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_7 : check_dict_case_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_8 : check_dict_case_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_9 : check_dict_case_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_10 : check_dict_case_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_11 : check_dict_case_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_12 : check_dict_case_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_check_dict_case_partial_solve_wit_13 : check_dict_case_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_39 : check_dict_case_safety_wit_39 (programVariables := programVariables)
  proof_of_check_dict_case_safety_wit_41 : check_dict_case_safety_wit_41 (programVariables := programVariables)
  proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2 (programVariables := programVariables)
  proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4 (programVariables := programVariables)
  proof_of_check_dict_case_entail_wit_5_1 : check_dict_case_entail_wit_5_1 (programVariables := programVariables)
  proof_of_check_dict_case_entail_wit_5_2 : check_dict_case_entail_wit_5_2 (programVariables := programVariables)
  proof_of_check_dict_case_entail_wit_6 : check_dict_case_entail_wit_6 (programVariables := programVariables)
  proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2 (programVariables := programVariables)
  proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3 (programVariables := programVariables)
  proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4 (programVariables := programVariables)
  proof_of_check_dict_case_return_wit_5 : check_dict_case_return_wit_5 (programVariables := programVariables)
  proof_of_check_dict_case_return_wit_6 : check_dict_case_return_wit_6 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal
