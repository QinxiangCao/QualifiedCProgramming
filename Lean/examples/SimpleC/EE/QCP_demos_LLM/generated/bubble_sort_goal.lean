import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program
import SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program_spec
import SimpleC.EE.QCP_demos_LLM.bubble_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance bubble_sort_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def bubble_sort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bubble_sort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= (n - 1))) (PreH5 : (Permutation l a)) (PreH6 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH7 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (i = (0 : Int))) (PreH3 : (((@Zlength Int) (l)) = n)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (i = (0 : Int))) (PreH3 : (((@Zlength Int) (l)) = n)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= (n - 1))) (PreH5 : (Permutation l a)) (PreH6 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH7 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ False ”

noncomputable def bubble_sort_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bubble_sort_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a)
|--
  “ (((n - 1) - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n - 1) - i)) ”

noncomputable def bubble_sort_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) <= (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) <= (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def bubble_sort_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) ,
  (intArray.full arr n l)
|--
  (“ (n = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((@Zlength Int) (l)) = n) ”
  &&  (intArray.full arr n l))
  ||
  (EX a : (List Int),
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - (0 : Int))) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (0 : Int)))) ∧ ((n - (0 : Int)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ”
  &&  (intArray.full arr n a))

noncomputable def bubble_sort_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
|--
  EX a_2 : (List Int),
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a_2) ((0 : Int))))) ”
  &&  (intArray.full arr n a_2)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a) ((0 : Int))))) ”
  &&  emp
)

noncomputable def bubble_sort_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a) ((0 : Int)))))

noncomputable def bubble_sort_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))))
|--
  EX a_2 : (List Int),
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((n - 1) - i)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_2) ((0 : Int))))) ”
  &&  (intArray.full arr n a_2)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ((0 : Int))))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ((0 : Int))) <= ((@Znth Int) (q) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))))) ” &&
  “ (Permutation l ((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))))) = n) ”
  &&  emp
)

noncomputable def bubble_sort_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ((0 : Int)))))

noncomputable def bubble_sort_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ((0 : Int))) <= ((@Znth Int) (q) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a))))) ((0 : Int)))))

noncomputable def bubble_sort_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (increasing ((@sublist Int) ((n - i)) (n) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))))))

noncomputable def bubble_sort_entail_wit_3_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (Permutation l ((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))))

noncomputable def bubble_sort_entail_wit_3_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((j + 1)) ((Znth j a (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))))) = n)

noncomputable def bubble_sort_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) <= (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
|--
  EX a_2 : (List Int),
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((n - 1) - i)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_2) ((0 : Int))))) ”
  &&  (intArray.full arr n a_2)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) <= (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a) ((0 : Int))))) ”
  &&  emp
)

noncomputable def bubble_sort_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) <= (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a) ((0 : Int)))))

noncomputable def bubble_sort_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a)
|--
  EX a_2 : (List Int),
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - (i + 1))) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i + 1)))) ∧ ((n - (i + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ”
  &&  (intArray.full arr n a_2)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i + 1)))) ∧ ((n - (i + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((n - (i + 1))) (n) (a))) ”
  &&  emp
)

noncomputable def bubble_sort_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i + 1)))) ∧ ((n - (i + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))

noncomputable def bubble_sort_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (increasing ((@sublist Int) ((n - (i + 1))) (n) (a)))

noncomputable def bubble_sort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) ,
  (intArray.full arr n l)
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) ,
  TT && emp 
|--
  “ (increasing l) ” &&
  “ (Permutation l l) ”
  &&  emp
)

noncomputable def bubble_sort_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) ,
  (increasing l)

noncomputable def bubble_sort_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) ,
  (Permutation l l)

noncomputable def bubble_sort_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  TT && emp 
|--
  “ (increasing a) ”
  &&  emp
)

noncomputable def bubble_sort_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) ,
  (increasing a)

noncomputable def bubble_sort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
|--
  “ (j < ((n - 1) - i)) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int))))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j a (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n a)

noncomputable def bubble_sort_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i))) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i))) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
|--
  “ (j < ((n - 1) - i)) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int))))) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |-> ((Znth (j + 1) a (0 : Int))))
  ** (intArray.missing_i arr (j + 1) (0 : Int) n a)

noncomputable def bubble_sort_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
|--
  “ ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int))) ” &&
  “ (j < ((n - 1) - i)) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int))))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j a (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n a)

noncomputable def bubble_sort_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
|--
  “ ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int))) ” &&
  “ (j < ((n - 1) - i)) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int))))) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |-> ((Znth (j + 1) a (0 : Int))))
  ** (intArray.missing_i arr (j + 1) (0 : Int) n a)

noncomputable def bubble_sort_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n a)
|--
  “ ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int))) ” &&
  “ (j < ((n - 1) - i)) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int))))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr j (0 : Int) n a)

noncomputable def bubble_sort_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int)))) (PreH2 : (j < ((n - 1) - i))) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i))) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int)))))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))
|--
  “ ((Znth j a (0 : Int)) > (Znth (j + 1) a (0 : Int))) ” &&
  “ (j < ((n - 1) - i)) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (j) (a) ((0 : Int))))) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr (j + 1) (0 : Int) n ((@replace_Znth Int) (j) ((Znth (j + 1) a (0 : Int))) (a)))

noncomputable def bubble_sort_alter_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((False ∨ (True ∧ (n = (0 : Int)))) ∨ (True ∧ (n > (0 : Int)))) ”

noncomputable def bubble_sort_alter_safety_wit_2_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n = (0 : Int))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bubble_sort_alter_safety_wit_3_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bubble_sort_alter_safety_wit_4_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= (n - 1))) (PreH5 : (Permutation l a)) (PreH6 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH7 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH8 : (n >= (0 : Int))) (PreH9 : (n <= 100000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_alter_safety_wit_5_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (i = (0 : Int))) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n >= (0 : Int))) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (n = (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_alter_safety_wit_6_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (i = (0 : Int))) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n >= (0 : Int))) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (n = (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_safety_wit_7_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= (n - 1))) (PreH5 : (Permutation l a)) (PreH6 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH7 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH8 : (n >= (0 : Int))) (PreH9 : (n <= 100000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_safety_wit_8_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ False ”

noncomputable def bubble_sort_alter_safety_wit_9_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bubble_sort_alter_safety_wit_10_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a_2)) = n)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i_2))) (PreH6 : (Permutation l a_2)) (PreH7 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH10 : (i < (n - 1))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Int) (a)) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (Permutation l a)) (PreH16 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH17 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH18 : (n >= (0 : Int))) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Int) (l)) = n)) (PreH21 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ (((n - 1) - i_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n - 1) - i_2)) ”

noncomputable def bubble_sort_alter_safety_wit_11_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a_2)) = n)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i_2))) (PreH6 : (Permutation l a_2)) (PreH7 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH10 : (i < (n - 1))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Int) (a)) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (Permutation l a)) (PreH16 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH17 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH18 : (n >= (0 : Int))) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Int) (l)) = n)) (PreH21 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_alter_safety_wit_12_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a_2)) = n)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i_2))) (PreH6 : (Permutation l a_2)) (PreH7 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH10 : (i < (n - 1))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Int) (a)) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (Permutation l a)) (PreH16 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH17 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH18 : (n >= (0 : Int))) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Int) (l)) = n)) (PreH21 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_safety_wit_13_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter_safety_wit_14_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_safety_wit_15_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a_2 (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter_safety_wit_16_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a_2 (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_safety_wit_17_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a_2 (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter_safety_wit_18_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a_2 (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_safety_wit_19_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter_safety_wit_20_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_safety_wit_21_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter_safety_wit_22_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_safety_wit_23_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ ((i_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + 1)) ”

noncomputable def bubble_sort_alter_safety_wit_24_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter_entail_wit_1_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n = (0 : Int))) ,
  (intArray.full arr n l)
|--
  “ (n = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n = (0 : Int)) ”
  &&  (intArray.full arr n l)

noncomputable def bubble_sort_alter_entail_wit_2_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  (intArray.full arr n l)
|--
  EX a : (List Int),
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - (0 : Int))) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (0 : Int)))) ∧ ((n - (0 : Int)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (0 : Int)))) ∧ ((n - (0 : Int)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (l) ((0 : Int))) <= ((@Znth Int) (q) (l) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((n - (0 : Int))) (n) (l))) ” &&
  “ (Permutation l l) ”
  &&  emp
)

noncomputable def bubble_sort_alter_entail_wit_2_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (0 : Int)))) ∧ ((n - (0 : Int)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (l) ((0 : Int))) <= ((@Znth Int) (q) (l) ((0 : Int)))))

noncomputable def bubble_sort_alter_entail_wit_2_normal_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  (increasing ((@sublist Int) ((n - (0 : Int))) (n) (l)))

noncomputable def bubble_sort_alter_entail_wit_2_normal_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  (Permutation l l)

noncomputable def bubble_sort_alter_entail_wit_3_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  (intArray.full arr n a)
|--
  EX a_2 : (List Int),
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a_2)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a) ((0 : Int))))) ”
  &&  emp
)

noncomputable def bubble_sort_alter_entail_wit_3_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a) ((0 : Int)))))

noncomputable def bubble_sort_alter_entail_wit_4_1_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))
|--
  EX a_3 : (List Int),
  “ (((@Zlength Int) (a_3)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_3) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_3))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) (q) (a_3) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_3) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a_3)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))) <= ((@Znth Int) (q) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))))) ” &&
  “ (Permutation l ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))) = n) ”
  &&  emp
)

noncomputable def bubble_sort_alter_entail_wit_4_1_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int)))))

noncomputable def bubble_sort_alter_entail_wit_4_1_normal_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))) <= ((@Znth Int) (q) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int)))))

noncomputable def bubble_sort_alter_entail_wit_4_1_normal_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (increasing ((@sublist Int) ((n - i_2)) (n) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))))

noncomputable def bubble_sort_alter_entail_wit_4_1_normal_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (Permutation l ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))

noncomputable def bubble_sort_alter_entail_wit_4_1_normal_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))) = n)

noncomputable def bubble_sort_alter_entail_wit_4_2_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  EX a_3 : (List Int),
  “ (((@Zlength Int) (a_3)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_3) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_3))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) (q) (a_3) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_3) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a_3)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_2) ((0 : Int))))) ”
  &&  emp
)

noncomputable def bubble_sort_alter_entail_wit_4_2_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_2) ((0 : Int)))))

noncomputable def bubble_sort_alter_entail_wit_5_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  EX a_3 : (List Int),
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a_3)) = n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= (n - 1)) ” &&
  “ (Permutation l a_3) ” &&
  “ (increasing ((@sublist Int) ((n - (i_2 + 1))) (n) (a_3))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i_2 + 1)))) ∧ ((n - (i_2 + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) (q) (a_3) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a_3)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i_2 + 1)))) ∧ ((n - (i_2 + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((n - (i_2 + 1))) (n) (a_2))) ”
  &&  emp
)

noncomputable def bubble_sort_alter_entail_wit_5_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i_2 + 1)))) ∧ ((n - (i_2 + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))

noncomputable def bubble_sort_alter_entail_wit_5_normal_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (increasing ((@sublist Int) ((n - (i_2 + 1))) (n) (a_2)))

noncomputable def bubble_sort_alter_return_wit_1_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  (intArray.full arr n l)
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  TT && emp 
|--
  “ (increasing l) ” &&
  “ (Permutation l l) ”
  &&  emp
)

noncomputable def bubble_sort_alter_return_wit_1_zero_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  (increasing l)

noncomputable def bubble_sort_alter_return_wit_1_zero_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  (Permutation l l)

noncomputable def bubble_sort_alter_return_wit_2_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  (intArray.full arr n a)
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ (increasing a) ”
  &&  emp
)

noncomputable def bubble_sort_alter_return_wit_2_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  (increasing a)

noncomputable def bubble_sort_alter_partial_solve_wit_1_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j a_2 (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n a_2)

noncomputable def bubble_sort_alter_partial_solve_wit_2_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |-> ((Znth (j + 1) a_2 (0 : Int))))
  ** (intArray.missing_i arr (j + 1) (0 : Int) n a_2)

noncomputable def bubble_sort_alter_partial_solve_wit_3_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int))) ” &&
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j a_2 (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n a_2)

noncomputable def bubble_sort_alter_partial_solve_wit_4_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int))) ” &&
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |-> ((Znth (j + 1) a_2 (0 : Int))))
  ** (intArray.missing_i arr (j + 1) (0 : Int) n a_2)

noncomputable def bubble_sort_alter_partial_solve_wit_5_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int))) ” &&
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr j (0 : Int) n a_2)

noncomputable def bubble_sort_alter_partial_solve_wit_6_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))
|--
  “ ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int))) ” &&
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr (j + 1) (0 : Int) n ((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))

noncomputable def bubble_sort_alter1_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((False ∨ (True ∧ (n = (0 : Int)))) ∨ (True ∧ (n > (0 : Int)))) ”

noncomputable def bubble_sort_alter1_safety_wit_2_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n = (0 : Int))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bubble_sort_alter1_safety_wit_3_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bubble_sort_alter1_safety_wit_4_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= (n - 1))) (PreH5 : (Permutation l a)) (PreH6 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH7 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH8 : (n >= (0 : Int))) (PreH9 : (n <= 100000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_5_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (i = (0 : Int))) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n >= (0 : Int))) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (n = (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_6_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (i = (0 : Int))) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n >= (0 : Int))) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (n = (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_safety_wit_7_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (((@Zlength Int) (a)) = n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= (n - 1))) (PreH5 : (Permutation l a)) (PreH6 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH7 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH8 : (n >= (0 : Int))) (PreH9 : (n <= 100000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_safety_wit_8_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ False ”

noncomputable def bubble_sort_alter1_safety_wit_9_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n a)
  ** ((( &( "j" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def bubble_sort_alter1_safety_wit_10_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a_2)) = n)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i_2))) (PreH6 : (Permutation l a_2)) (PreH7 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH10 : (i < (n - 1))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Int) (a)) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (Permutation l a)) (PreH16 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH17 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH18 : (n >= (0 : Int))) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Int) (l)) = n)) (PreH21 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ (((n - 1) - i_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n - 1) - i_2)) ”

noncomputable def bubble_sort_alter1_safety_wit_11_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a_2)) = n)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i_2))) (PreH6 : (Permutation l a_2)) (PreH7 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH10 : (i < (n - 1))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Int) (a)) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (Permutation l a)) (PreH16 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH17 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH18 : (n >= (0 : Int))) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Int) (l)) = n)) (PreH21 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_12_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a_2)) = n)) (PreH2 : ((0 : Int) <= i_2)) (PreH3 : (i_2 < (n - 1))) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= ((n - 1) - i_2))) (PreH6 : (Permutation l a_2)) (PreH7 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH10 : (i < (n - 1))) (PreH11 : (1 <= n)) (PreH12 : (((@Zlength Int) (a)) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (Permutation l a)) (PreH16 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH17 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH18 : (n >= (0 : Int))) (PreH19 : (n <= 100000)) (PreH20 : (((@Zlength Int) (l)) = n)) (PreH21 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_safety_wit_13_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_14_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_safety_wit_15_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a_2 (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_16_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a_2 (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_safety_wit_17_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a_2 (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_18_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j a_2 (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_safety_wit_19_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_20_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_safety_wit_21_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_22_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_safety_wit_23_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ ((i_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + 1)) ”

noncomputable def bubble_sort_alter1_safety_wit_24_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def bubble_sort_alter1_entail_wit_1_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n = (0 : Int))) ,
  (intArray.full arr n l)
|--
  “ (n = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n = (0 : Int)) ”
  &&  (intArray.full arr n l)

noncomputable def bubble_sort_alter1_entail_wit_2_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  (intArray.full arr n l)
|--
  EX a : (List Int),
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - (0 : Int))) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (0 : Int)))) ∧ ((n - (0 : Int)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (0 : Int)))) ∧ ((n - (0 : Int)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (l) ((0 : Int))) <= ((@Znth Int) (q) (l) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((n - (0 : Int))) (n) (l))) ” &&
  “ (Permutation l l) ”
  &&  emp
)

noncomputable def bubble_sort_alter1_entail_wit_2_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (0 : Int)))) ∧ ((n - (0 : Int)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (l) ((0 : Int))) <= ((@Znth Int) (q) (l) ((0 : Int)))))

noncomputable def bubble_sort_alter1_entail_wit_2_normal_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  (increasing ((@sublist Int) ((n - (0 : Int))) (n) (l)))

noncomputable def bubble_sort_alter1_entail_wit_2_normal_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : (n > (0 : Int))) ,
  (Permutation l l)

noncomputable def bubble_sort_alter1_entail_wit_3_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  (intArray.full arr n a)
|--
  EX a_2 : (List Int),
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a_2)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a) ((0 : Int))))) ”
  &&  emp
)

noncomputable def bubble_sort_alter1_entail_wit_3_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (0 : Int))) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) ((0 : Int)) (a) ((0 : Int)))))

noncomputable def bubble_sort_alter1_entail_wit_4_1_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))
|--
  EX a_3 : (List Int),
  “ (((@Zlength Int) (a_3)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_3) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_3))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) (q) (a_3) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_3) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a_3)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))) <= ((@Znth Int) (q) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))))) ” &&
  “ (Permutation l ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))) = n) ”
  &&  emp
)

noncomputable def bubble_sort_alter1_entail_wit_4_1_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int)))))

noncomputable def bubble_sort_alter1_entail_wit_4_1_normal_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int))) <= ((@Znth Int) (q) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2))))) ((0 : Int)))))

noncomputable def bubble_sort_alter1_entail_wit_4_1_normal_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (increasing ((@sublist Int) ((n - i_2)) (n) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))))

noncomputable def bubble_sort_alter1_entail_wit_4_1_normal_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (Permutation l ((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))

noncomputable def bubble_sort_alter1_entail_wit_4_1_normal_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((j + 1)) ((Znth j a_2 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))))) = n)

noncomputable def bubble_sort_alter1_entail_wit_4_2_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  EX a_3 : (List Int),
  “ (((@Zlength Int) (a_3)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_3) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_3))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) (q) (a_3) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_3) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a_3)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_2) ((0 : Int))))) ”
  &&  emp
)

noncomputable def bubble_sort_alter1_entail_wit_4_2_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) <= (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (j + 1))) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) ((j + 1)) (a_2) ((0 : Int)))))

noncomputable def bubble_sort_alter1_entail_wit_5_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n a_2)
|--
  EX a_3 : (List Int),
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a_3)) = n) ” &&
  “ ((0 : Int) <= (i_2 + 1)) ” &&
  “ ((i_2 + 1) <= (n - 1)) ” &&
  “ (Permutation l a_3) ” &&
  “ (increasing ((@sublist Int) ((n - (i_2 + 1))) (n) (a_3))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i_2 + 1)))) ∧ ((n - (i_2 + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_3) ((0 : Int))) <= ((@Znth Int) (q) (a_3) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (intArray.full arr n a_3)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i_2 + 1)))) ∧ ((n - (i_2 + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ (increasing ((@sublist Int) ((n - (i_2 + 1))) (n) (a_2))) ”
  &&  emp
)

noncomputable def bubble_sort_alter1_entail_wit_5_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - (i_2 + 1)))) ∧ ((n - (i_2 + 1)) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))

noncomputable def bubble_sort_alter1_entail_wit_5_normal_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (increasing ((@sublist Int) ((n - (i_2 + 1))) (n) (a_2)))

noncomputable def bubble_sort_alter1_return_wit_1_zero [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  (intArray.full arr n l)
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  TT && emp 
|--
  “ (increasing l) ” &&
  “ (Permutation l l) ”
  &&  emp
)

noncomputable def bubble_sort_alter1_return_wit_1_zero_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  (increasing l)

noncomputable def bubble_sort_alter1_return_wit_1_zero_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (n = (0 : Int))) (PreH3 : (i = (0 : Int))) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (n >= (0 : Int))) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : (n = (0 : Int))) ,
  (Permutation l l)

noncomputable def bubble_sort_alter1_return_wit_2_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  (intArray.full arr n a)
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  TT && emp 
|--
  “ (increasing a) ”
  &&  emp
)

noncomputable def bubble_sort_alter1_return_wit_2_normal_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (((@Zlength Int) (a)) = n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n - 1))) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH9 : (n >= (0 : Int))) (PreH10 : (n <= 100000)) (PreH11 : (((@Zlength Int) (l)) = n)) (PreH12 : (n > (0 : Int))) ,
  (increasing a)

noncomputable def bubble_sort_alter1_partial_solve_wit_1_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j a_2 (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n a_2)

noncomputable def bubble_sort_alter1_partial_solve_wit_2_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - i_2))) (PreH2 : (((@Zlength Int) (a_2)) = n)) (PreH3 : ((0 : Int) <= i_2)) (PreH4 : (i_2 < (n - 1))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ((n - 1) - i_2))) (PreH7 : (Permutation l a_2)) (PreH8 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH11 : (i < (n - 1))) (PreH12 : (1 <= n)) (PreH13 : (((@Zlength Int) (a)) = n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (Permutation l a)) (PreH17 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH19 : (n >= (0 : Int))) (PreH20 : (n <= 100000)) (PreH21 : (((@Zlength Int) (l)) = n)) (PreH22 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |-> ((Znth (j + 1) a_2 (0 : Int))))
  ** (intArray.missing_i arr (j + 1) (0 : Int) n a_2)

noncomputable def bubble_sort_alter1_partial_solve_wit_3_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int))) ” &&
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j a_2 (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n a_2)

noncomputable def bubble_sort_alter1_partial_solve_wit_4_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int))) ” &&
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |-> ((Znth (j + 1) a_2 (0 : Int))))
  ** (intArray.missing_i arr (j + 1) (0 : Int) n a_2)

noncomputable def bubble_sort_alter1_partial_solve_wit_5_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n a_2)
|--
  “ ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int))) ” &&
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr j (0 : Int) n a_2)

noncomputable def bubble_sort_alter1_partial_solve_wit_6_normal [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (a : (List Int)) (i : Int) (a_2 : (List Int)) (i_2 : Int) (j : Int) ,
forall (PreH1 : ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int)))) (PreH2 : (j < ((n - 1) - i_2))) (PreH3 : (((@Zlength Int) (a_2)) = n)) (PreH4 : ((0 : Int) <= i_2)) (PreH5 : (i_2 < (n - 1))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ((n - 1) - i_2))) (PreH8 : (Permutation l a_2)) (PreH9 : (increasing ((@sublist Int) ((n - i_2)) (n) (a_2)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int)))))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int)))))) (PreH12 : (i < (n - 1))) (PreH13 : (1 <= n)) (PreH14 : (((@Zlength Int) (a)) = n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= (n - 1))) (PreH17 : (Permutation l a)) (PreH18 : (increasing ((@sublist Int) ((n - i)) (n) (a)))) (PreH19 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int)))))) (PreH20 : (n >= (0 : Int))) (PreH21 : (n <= 100000)) (PreH22 : (((@Zlength Int) (l)) = n)) (PreH23 : (n > (0 : Int))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))
|--
  “ ((Znth j a_2 (0 : Int)) > (Znth (j + 1) a_2 (0 : Int))) ” &&
  “ (j < ((n - 1) - i_2)) ” &&
  “ (((@Zlength Int) (a_2)) = n) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - i_2)) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((n - i_2)) (n) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i_2))) ∧ ((n - i_2) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (q) (a_2) ((0 : Int))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < j)) -> (((@Znth Int) (p) (a_2) ((0 : Int))) <= ((@Znth Int) (j) (a_2) ((0 : Int))))) ” &&
  “ (i < (n - 1)) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (a)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((n - i)) (n) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (n - i))) ∧ ((n - i) <= q)) ∧ (q < n)) -> (((@Znth Int) (p) (a) ((0 : Int))) <= ((@Znth Int) (q) (a) ((0 : Int))))) ” &&
  “ (n >= (0 : Int)) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (n > (0 : Int)) ”
  &&  (((arr + ((j + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr (j + 1) (0 : Int) n ((@replace_Znth Int) (j) ((Znth (j + 1) a_2 (0 : Int))) (a_2)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_bubble_sort_safety_wit_1 : bubble_sort_safety_wit_1 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_2 : bubble_sort_safety_wit_2 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_3 : bubble_sort_safety_wit_3 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_4 : bubble_sort_safety_wit_4 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_5 : bubble_sort_safety_wit_5 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_6 : bubble_sort_safety_wit_6 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_7 : bubble_sort_safety_wit_7 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_8 : bubble_sort_safety_wit_8 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_9 : bubble_sort_safety_wit_9 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_10 : bubble_sort_safety_wit_10 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_11 : bubble_sort_safety_wit_11 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_12 : bubble_sort_safety_wit_12 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_13 : bubble_sort_safety_wit_13 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_14 : bubble_sort_safety_wit_14 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_15 : bubble_sort_safety_wit_15 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_16 : bubble_sort_safety_wit_16 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_17 : bubble_sort_safety_wit_17 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_18 : bubble_sort_safety_wit_18 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_19 : bubble_sort_safety_wit_19 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_20 : bubble_sort_safety_wit_20 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_21 : bubble_sort_safety_wit_21 (programVariables := programVariables)
  proof_of_bubble_sort_safety_wit_22 : bubble_sort_safety_wit_22 (programVariables := programVariables)
  proof_of_bubble_sort_partial_solve_wit_1 : bubble_sort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_bubble_sort_partial_solve_wit_2 : bubble_sort_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_bubble_sort_partial_solve_wit_3 : bubble_sort_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_bubble_sort_partial_solve_wit_4 : bubble_sort_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_bubble_sort_partial_solve_wit_5 : bubble_sort_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_bubble_sort_partial_solve_wit_6 : bubble_sort_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_1 : bubble_sort_alter_safety_wit_1 (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_2_zero : bubble_sort_alter_safety_wit_2_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_3_normal : bubble_sort_alter_safety_wit_3_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_4_normal : bubble_sort_alter_safety_wit_4_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_5_zero : bubble_sort_alter_safety_wit_5_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_6_zero : bubble_sort_alter_safety_wit_6_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_7_normal : bubble_sort_alter_safety_wit_7_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_8_zero : bubble_sort_alter_safety_wit_8_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_9_normal : bubble_sort_alter_safety_wit_9_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_10_normal : bubble_sort_alter_safety_wit_10_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_11_normal : bubble_sort_alter_safety_wit_11_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_12_normal : bubble_sort_alter_safety_wit_12_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_13_normal : bubble_sort_alter_safety_wit_13_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_14_normal : bubble_sort_alter_safety_wit_14_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_15_normal : bubble_sort_alter_safety_wit_15_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_16_normal : bubble_sort_alter_safety_wit_16_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_17_normal : bubble_sort_alter_safety_wit_17_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_18_normal : bubble_sort_alter_safety_wit_18_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_19_normal : bubble_sort_alter_safety_wit_19_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_20_normal : bubble_sort_alter_safety_wit_20_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_21_normal : bubble_sort_alter_safety_wit_21_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_22_normal : bubble_sort_alter_safety_wit_22_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_23_normal : bubble_sort_alter_safety_wit_23_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_safety_wit_24_normal : bubble_sort_alter_safety_wit_24_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_entail_wit_1_zero : bubble_sort_alter_entail_wit_1_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter_partial_solve_wit_1_normal : bubble_sort_alter_partial_solve_wit_1_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_partial_solve_wit_2_normal : bubble_sort_alter_partial_solve_wit_2_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_partial_solve_wit_3_normal : bubble_sort_alter_partial_solve_wit_3_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_partial_solve_wit_4_normal : bubble_sort_alter_partial_solve_wit_4_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_partial_solve_wit_5_normal : bubble_sort_alter_partial_solve_wit_5_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_partial_solve_wit_6_normal : bubble_sort_alter_partial_solve_wit_6_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_1 : bubble_sort_alter1_safety_wit_1 (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_2_zero : bubble_sort_alter1_safety_wit_2_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_3_normal : bubble_sort_alter1_safety_wit_3_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_4_normal : bubble_sort_alter1_safety_wit_4_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_5_zero : bubble_sort_alter1_safety_wit_5_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_6_zero : bubble_sort_alter1_safety_wit_6_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_7_normal : bubble_sort_alter1_safety_wit_7_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_8_zero : bubble_sort_alter1_safety_wit_8_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_9_normal : bubble_sort_alter1_safety_wit_9_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_10_normal : bubble_sort_alter1_safety_wit_10_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_11_normal : bubble_sort_alter1_safety_wit_11_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_12_normal : bubble_sort_alter1_safety_wit_12_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_13_normal : bubble_sort_alter1_safety_wit_13_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_14_normal : bubble_sort_alter1_safety_wit_14_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_15_normal : bubble_sort_alter1_safety_wit_15_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_16_normal : bubble_sort_alter1_safety_wit_16_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_17_normal : bubble_sort_alter1_safety_wit_17_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_18_normal : bubble_sort_alter1_safety_wit_18_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_19_normal : bubble_sort_alter1_safety_wit_19_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_20_normal : bubble_sort_alter1_safety_wit_20_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_21_normal : bubble_sort_alter1_safety_wit_21_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_22_normal : bubble_sort_alter1_safety_wit_22_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_23_normal : bubble_sort_alter1_safety_wit_23_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_safety_wit_24_normal : bubble_sort_alter1_safety_wit_24_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_entail_wit_1_zero : bubble_sort_alter1_entail_wit_1_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter1_partial_solve_wit_1_normal : bubble_sort_alter1_partial_solve_wit_1_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_partial_solve_wit_2_normal : bubble_sort_alter1_partial_solve_wit_2_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_partial_solve_wit_3_normal : bubble_sort_alter1_partial_solve_wit_3_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_partial_solve_wit_4_normal : bubble_sort_alter1_partial_solve_wit_4_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_partial_solve_wit_5_normal : bubble_sort_alter1_partial_solve_wit_5_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_partial_solve_wit_6_normal : bubble_sort_alter1_partial_solve_wit_6_normal (programVariables := programVariables)
  proof_of_bubble_sort_entail_wit_1 : bubble_sort_entail_wit_1 (programVariables := programVariables)
  proof_of_bubble_sort_entail_wit_2 : bubble_sort_entail_wit_2 (programVariables := programVariables)
  proof_of_bubble_sort_entail_wit_3_1 : bubble_sort_entail_wit_3_1 (programVariables := programVariables)
  proof_of_bubble_sort_entail_wit_3_2 : bubble_sort_entail_wit_3_2 (programVariables := programVariables)
  proof_of_bubble_sort_entail_wit_4 : bubble_sort_entail_wit_4 (programVariables := programVariables)
  proof_of_bubble_sort_return_wit_1 : bubble_sort_return_wit_1 (programVariables := programVariables)
  proof_of_bubble_sort_return_wit_2 : bubble_sort_return_wit_2 (programVariables := programVariables)
  proof_of_bubble_sort_alter_entail_wit_2_normal : bubble_sort_alter_entail_wit_2_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_entail_wit_3_normal : bubble_sort_alter_entail_wit_3_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_entail_wit_4_1_normal : bubble_sort_alter_entail_wit_4_1_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_entail_wit_4_2_normal : bubble_sort_alter_entail_wit_4_2_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_entail_wit_5_normal : bubble_sort_alter_entail_wit_5_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter_return_wit_1_zero : bubble_sort_alter_return_wit_1_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter_return_wit_2_normal : bubble_sort_alter_return_wit_2_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_entail_wit_2_normal : bubble_sort_alter1_entail_wit_2_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_entail_wit_3_normal : bubble_sort_alter1_entail_wit_3_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_entail_wit_4_1_normal : bubble_sort_alter1_entail_wit_4_1_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_entail_wit_4_2_normal : bubble_sort_alter1_entail_wit_4_2_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_entail_wit_5_normal : bubble_sort_alter1_entail_wit_5_normal (programVariables := programVariables)
  proof_of_bubble_sort_alter1_return_wit_1_zero : bubble_sort_alter1_return_wit_1_zero (programVariables := programVariables)
  proof_of_bubble_sort_alter1_return_wit_2_normal : bubble_sort_alter1_return_wit_2_normal (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.bubble_sort_goal
