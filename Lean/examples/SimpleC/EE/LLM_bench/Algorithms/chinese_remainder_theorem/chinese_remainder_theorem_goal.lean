import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program
import SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance chinese_remainder_theorem_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def chinese_remainder_theorem_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (moduli_l)))) (PreH2 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH3 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH6 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH7 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH8 : (1 <= (CRTProduct (moduli_l)))) (PreH9 : ((CRTProduct (moduli_l)) <= 46340)) ,
  ((( &( "product" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def chinese_remainder_theorem_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (moduli_l)))) (PreH2 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH3 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH6 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH7 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH8 : (1 <= (CRTProduct (moduli_l)))) (PreH9 : ((CRTProduct (moduli_l)) <= 46340)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "product" ) )) # Int |-> (1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((product * (Znth i moduli_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (product * (Znth i moduli_l (0 : Int)))) ”
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((product * (Znth i moduli_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (product * (Znth i moduli_l (0 : Int)))) ”
)

noncomputable def chinese_remainder_theorem_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((product * (Znth i moduli_l (0 : Int))) <= INT_MAX) ”

noncomputable def chinese_remainder_theorem_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((INT_MIN) <= (product * (Znth i moduli_l (0 : Int)))) ”

noncomputable def chinese_remainder_theorem_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "product" ) )) # Int |-> ((product * (Znth i moduli_l (0 : Int)))))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def chinese_remainder_theorem_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "product" ) )) # Int |-> ((product * (Znth i moduli_l (0 : Int)))))
  ** (intArray.full remainders n remainders_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def chinese_remainder_theorem_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((product ≠ (INT_MIN)) ∨ ((Znth i moduli_l (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth i moduli_l (0 : Int)) ≠ (0 : Int)) ”
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((product ≠ (INT_MIN)) ∨ ((Znth i moduli_l (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth i moduli_l (0 : Int)) ≠ (0 : Int)) ”
)

noncomputable def chinese_remainder_theorem_safety_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((product ≠ (INT_MIN)) ∨ ((Znth i moduli_l (0 : Int)) ≠ (-1))) ”

noncomputable def chinese_remainder_theorem_safety_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((Znth i moduli_l (0 : Int)) ≠ (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  ((( &( "term" ) )) # Int |->_)
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ (((x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) ≠ (-9223372036854775808)) ∨ (product ≠ (-1))) ” &&
  “ (product ≠ (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  ((( &( "term" ) )) # Int |->_)
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x_v * (Z.quot product (Znth i moduli_l (0 : Int))))) ”

noncomputable def chinese_remainder_theorem_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32))))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) ≠ (INT_MIN)) ∨ (product ≠ (-1))) ” &&
  “ (product ≠ (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32))))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int)))) ”
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32))))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int)))) ”
)

noncomputable def chinese_remainder_theorem_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32))))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) <= INT_MAX) ”

noncomputable def chinese_remainder_theorem_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32))))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((INT_MIN) <= ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int)))) ”

noncomputable def chinese_remainder_theorem_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) ”

noncomputable def chinese_remainder_theorem_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> (((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) ≠ (INT_MIN)) ∨ (product ≠ (-1))) ” &&
  “ (product ≠ (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> (((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product))) ”

noncomputable def chinese_remainder_theorem_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) ≠ (INT_MIN)) ∨ (product ≠ (-1))) ” &&
  “ (product ≠ (0 : Int)) ”

noncomputable def chinese_remainder_theorem_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product))) ”
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product))) ”
)

noncomputable def chinese_remainder_theorem_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) <= INT_MAX) ”

noncomputable def chinese_remainder_theorem_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** ((( &( "term" ) )) # Int |-> ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)))
  ** ((( &( "coefficient" ) )) # Int |-> (x_v))
  ** ((( &( "unused" ) )) # Int |-> (y_v))
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((INT_MIN) <= (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product))) ”

noncomputable def chinese_remainder_theorem_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> ((Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def chinese_remainder_theorem_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> ((Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def chinese_remainder_theorem_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> ((Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def chinese_remainder_theorem_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> ((Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def chinese_remainder_theorem_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (moduli_l)))) (PreH2 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH3 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH6 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH7 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH8 : (1 <= (CRTProduct (moduli_l)))) (PreH9 : ((CRTProduct (moduli_l)) <= 46340)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 = (CRTProduct (((@sublist Int) ((0 : Int)) ((0 : Int)) (moduli_l))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ”
  &&  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (moduli_l)))) (PreH2 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH3 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH6 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH7 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH8 : (1 <= (CRTProduct (moduli_l)))) (PreH9 : ((CRTProduct (moduli_l)) <= 46340)) ,
  TT && emp 
|--
  “ (1 = (CRTProduct (((@sublist Int) ((0 : Int)) ((0 : Int)) (moduli_l))))) ”
  &&  emp
)

noncomputable def chinese_remainder_theorem_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (moduli_l)))) (PreH2 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH3 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH6 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH7 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH8 : (1 <= (CRTProduct (moduli_l)))) (PreH9 : ((CRTProduct (moduli_l)) <= 46340)) ,
  (1 = (CRTProduct (((@sublist Int) ((0 : Int)) ((0 : Int)) (moduli_l)))))

noncomputable def chinese_remainder_theorem_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full moduli n moduli_l)
  ** (intArray.full remainders n remainders_l)
|--
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((product * (Znth i moduli_l (0 : Int))) = (CRTProduct (((@sublist Int) ((0 : Int)) ((i + 1)) (moduli_l))))) ” &&
  “ (1 <= (product * (Znth i moduli_l (0 : Int)))) ” &&
  “ ((product * (Znth i moduli_l (0 : Int))) <= (CRTProduct (moduli_l))) ”
  &&  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  TT && emp 
|--
  “ ((product * (Znth i moduli_l (0 : Int))) <= (CRTProduct (moduli_l))) ” &&
  “ (1 <= (product * (Znth i moduli_l (0 : Int)))) ” &&
  “ ((product * (Znth i moduli_l (0 : Int))) = (CRTProduct (((@sublist Int) ((0 : Int)) ((i + 1)) (moduli_l))))) ”
  &&  emp
)

noncomputable def chinese_remainder_theorem_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  ((product * (Znth i moduli_l (0 : Int))) <= (CRTProduct (moduli_l)))

noncomputable def chinese_remainder_theorem_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (1 <= (product * (Znth i moduli_l (0 : Int))))

noncomputable def chinese_remainder_theorem_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  ((product * (Znth i moduli_l (0 : Int))) = (CRTProduct (((@sublist Int) ((0 : Int)) ((i + 1)) (moduli_l)))))

noncomputable def chinese_remainder_theorem_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ (product = (CRTProduct (moduli_l))) ” &&
  “ (1 <= product) ” &&
  “ (product <= 46340) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < product) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l (0 : Int) (0 : Int)) ” &&
  “ (CRTUnprocessedZero moduli_l (0 : Int) (0 : Int)) ”
  &&  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  TT && emp 
|--
  “ (CRTUnprocessedZero moduli_l (0 : Int) (0 : Int)) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l (0 : Int) (0 : Int)) ” &&
  “ (product = (CRTProduct (moduli_l))) ”
  &&  emp
)

noncomputable def chinese_remainder_theorem_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (CRTUnprocessedZero moduli_l (0 : Int) (0 : Int))

noncomputable def chinese_remainder_theorem_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (CRTConsistentPrefix remainders_l moduli_l (0 : Int) (0 : Int))

noncomputable def chinese_remainder_theorem_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (product = (CRTProduct (moduli_l)))

noncomputable def chinese_remainder_theorem_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ (product = (CRTProduct (moduli_l))) ” &&
  “ (1 <= product) ” &&
  “ (product <= 46340) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product)) ” &&
  “ ((Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product) < product) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l (i + 1) (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product)) ” &&
  “ (CRTUnprocessedZero moduli_l (i + 1) (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product)) ”
  &&  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  TT && emp 
|--
  “ (CRTUnprocessedZero moduli_l (i + 1) (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product)) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l (i + 1) (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product)) ” &&
  “ ((Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product) < product) ” &&
  “ ((0 : Int) <= (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product)) ”
  &&  emp
)

noncomputable def chinese_remainder_theorem_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (CRTUnprocessedZero moduli_l (i + 1) (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product))

noncomputable def chinese_remainder_theorem_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (CRTConsistentPrefix remainders_l moduli_l (i + 1) (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product))

noncomputable def chinese_remainder_theorem_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  ((Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product) < product)

noncomputable def chinese_remainder_theorem_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) < (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  ((0 : Int) <= (Z.rem (result + ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) + product)) product))

noncomputable def chinese_remainder_theorem_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ (product = (CRTProduct (moduli_l))) ” &&
  “ (1 <= product) ” &&
  “ (product <= 46340) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product)) ” &&
  “ ((Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product) < product) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l (i + 1) (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product)) ” &&
  “ (CRTUnprocessedZero moduli_l (i + 1) (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product)) ”
  &&  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  TT && emp 
|--
  “ (CRTUnprocessedZero moduli_l (i + 1) (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product)) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l (i + 1) (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product)) ” &&
  “ ((Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product) < product) ” &&
  “ ((0 : Int) <= (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product)) ”
  &&  emp
)

noncomputable def chinese_remainder_theorem_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (CRTUnprocessedZero moduli_l (i + 1) (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product))

noncomputable def chinese_remainder_theorem_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  (CRTConsistentPrefix remainders_l moduli_l (i + 1) (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product))

noncomputable def chinese_remainder_theorem_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  ((Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product) < product)

noncomputable def chinese_remainder_theorem_entail_wit_4_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product) >= (0 : Int))) (PreH2 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (moduli_l)))) (PreH6 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH7 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH11 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH12 : (1 <= (CRTProduct (moduli_l)))) (PreH13 : ((CRTProduct (moduli_l)) <= 46340)) (PreH14 : (product = (CRTProduct (moduli_l)))) (PreH15 : (1 <= product)) (PreH16 : (product <= 46340)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= result)) (PreH20 : (result < product)) (PreH21 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH22 : (CRTUnprocessedZero moduli_l i result)) ,
  ((0 : Int) <= (Z.rem (result + (Z.rem ((signed_last_nbits ((Z.rem (x_v * (Z.quot product (Znth i moduli_l (0 : Int)))) product)) (32)) * (Znth i remainders_l (0 : Int))) product)) product))

noncomputable def chinese_remainder_theorem_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ (CanonicalCRTSolution remainders_l moduli_l result) ”
  &&  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  TT && emp 
|--
  “ (CanonicalCRTSolution remainders_l moduli_l result) ”
  &&  emp
)

noncomputable def chinese_remainder_theorem_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (CanonicalCRTSolution remainders_l moduli_l result)

noncomputable def chinese_remainder_theorem_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (i : Int) (product : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l)))))) (PreH14 : (1 <= product)) (PreH15 : (product <= (CRTProduct (moduli_l)))) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (product = (CRTProduct (((@sublist Int) ((0 : Int)) (i) (moduli_l))))) ” &&
  “ (1 <= product) ” &&
  “ (product <= (CRTProduct (moduli_l))) ”
  &&  (((moduli + (i * sizeof(INT)))) # Int |-> ((Znth i moduli_l (0 : Int))))
  ** (intArray.missing_i moduli i (0 : Int) n moduli_l)
  ** (intArray.full remainders n remainders_l)

noncomputable def chinese_remainder_theorem_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full remainders n remainders_l)
  ** (intArray.full moduli n moduli_l)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ (product = (CRTProduct (moduli_l))) ” &&
  “ (1 <= product) ” &&
  “ (product <= 46340) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= result) ” &&
  “ (result < product) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l i result) ” &&
  “ (CRTUnprocessedZero moduli_l i result) ”
  &&  (((moduli + (i * sizeof(INT)))) # Int |-> ((Znth i moduli_l (0 : Int))))
  ** (intArray.missing_i moduli i (0 : Int) n moduli_l)
  ** (intArray.full remainders n remainders_l)

noncomputable def chinese_remainder_theorem_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** (intArray.full remainders n remainders_l)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ (product = (CRTProduct (moduli_l))) ” &&
  “ (1 <= product) ” &&
  “ (product <= 46340) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= result) ” &&
  “ (result < product) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l i result) ” &&
  “ (CRTUnprocessedZero moduli_l i result) ”
  &&  (((moduli + (i * sizeof(INT)))) # Int |-> ((Znth i moduli_l (0 : Int))))
  ** (intArray.missing_i moduli i (0 : Int) n moduli_l)
  ** (intArray.full remainders n remainders_l)

noncomputable def chinese_remainder_theorem_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "unused" ) )) # Int |->_)
  ** ((( &( "coefficient" ) )) # Int |->_)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((Znth i moduli_l (0 : Int)) <= INT_MAX) ” &&
  “ (INT_MIN < (Znth i moduli_l (0 : Int))) ” &&
  “ ((Z.quot product (Znth i moduli_l (0 : Int))) <= INT_MAX) ” &&
  “ (INT_MIN < (Z.quot product (Znth i moduli_l (0 : Int)))) ”
) ∨
(
forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (product <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Z.quot product (Znth i moduli_l (0 : Int))) <= INT_MAX)) (PreH6 : (result >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (product >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((Z.quot product (Znth i moduli_l (0 : Int))) >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (n = ((@Zlength Int) (moduli_l)))) (PreH13 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH14 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH18 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH19 : (1 <= (CRTProduct (moduli_l)))) (PreH20 : ((CRTProduct (moduli_l)) <= 46340)) (PreH21 : (product = (CRTProduct (moduli_l)))) (PreH22 : (1 <= product)) (PreH23 : (product <= 46340)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= n)) (PreH26 : ((0 : Int) <= result)) (PreH27 : (result < product)) (PreH28 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH29 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "unused" ) )) # Int |->_)
  ** ((( &( "coefficient" ) )) # Int |->_)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ (INT_MIN < (Z.quot product (Znth i moduli_l (0 : Int)))) ” &&
  “ (INT_MIN < (Znth i moduli_l (0 : Int))) ” &&
  “ ((Znth i moduli_l (0 : Int)) <= INT_MAX) ”
)

noncomputable def chinese_remainder_theorem_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (product <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Z.quot product (Znth i moduli_l (0 : Int))) <= INT_MAX)) (PreH6 : (result >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (product >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((Z.quot product (Znth i moduli_l (0 : Int))) >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (n = ((@Zlength Int) (moduli_l)))) (PreH13 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH14 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH18 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH19 : (1 <= (CRTProduct (moduli_l)))) (PreH20 : ((CRTProduct (moduli_l)) <= 46340)) (PreH21 : (product = (CRTProduct (moduli_l)))) (PreH22 : (1 <= product)) (PreH23 : (product <= 46340)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= n)) (PreH26 : ((0 : Int) <= result)) (PreH27 : (result < product)) (PreH28 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH29 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "unused" ) )) # Int |->_)
  ** ((( &( "coefficient" ) )) # Int |->_)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ (INT_MIN < (Z.quot product (Znth i moduli_l (0 : Int)))) ”

noncomputable def chinese_remainder_theorem_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (product <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Z.quot product (Znth i moduli_l (0 : Int))) <= INT_MAX)) (PreH6 : (result >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (product >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((Z.quot product (Znth i moduli_l (0 : Int))) >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (n = ((@Zlength Int) (moduli_l)))) (PreH13 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH14 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH18 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH19 : (1 <= (CRTProduct (moduli_l)))) (PreH20 : ((CRTProduct (moduli_l)) <= 46340)) (PreH21 : (product = (CRTProduct (moduli_l)))) (PreH22 : (1 <= product)) (PreH23 : (product <= 46340)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= n)) (PreH26 : ((0 : Int) <= result)) (PreH27 : (result < product)) (PreH28 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH29 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "unused" ) )) # Int |->_)
  ** ((( &( "coefficient" ) )) # Int |->_)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ (INT_MIN < (Znth i moduli_l (0 : Int))) ”

noncomputable def chinese_remainder_theorem_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (product <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((Z.quot product (Znth i moduli_l (0 : Int))) <= INT_MAX)) (PreH6 : (result >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (product >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((Z.quot product (Znth i moduli_l (0 : Int))) >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (n = ((@Zlength Int) (moduli_l)))) (PreH13 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH14 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH18 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH19 : (1 <= (CRTProduct (moduli_l)))) (PreH20 : ((CRTProduct (moduli_l)) <= 46340)) (PreH21 : (product = (CRTProduct (moduli_l)))) (PreH22 : (1 <= product)) (PreH23 : (product <= 46340)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= n)) (PreH26 : ((0 : Int) <= result)) (PreH27 : (result < product)) (PreH28 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH29 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** ((( &( "unused" ) )) # Int |->_)
  ** ((( &( "coefficient" ) )) # Int |->_)
  ** ((( &( "partial_product" ) )) # Int |-> ((Z.quot product (Znth i moduli_l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "remainders" ) )) # Ptr |-> (remainders))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "product" ) )) # Int |-> (product))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** (intArray.full remainders n remainders_l)
|--
  “ ((Znth i moduli_l (0 : Int)) <= INT_MAX) ”

noncomputable def chinese_remainder_theorem_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (moduli_l)))) (PreH3 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH4 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH7 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH8 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH9 : (1 <= (CRTProduct (moduli_l)))) (PreH10 : ((CRTProduct (moduli_l)) <= 46340)) (PreH11 : (product = (CRTProduct (moduli_l)))) (PreH12 : (1 <= product)) (PreH13 : (product <= 46340)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= result)) (PreH17 : (result < product)) (PreH18 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH19 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** (intArray.full remainders n remainders_l)
|--
  “ (INT_MIN < (Z.quot product (Znth i moduli_l (0 : Int)))) ” &&
  “ ((Z.quot product (Znth i moduli_l (0 : Int))) <= INT_MAX) ” &&
  “ (INT_MIN < (Znth i moduli_l (0 : Int))) ” &&
  “ ((Znth i moduli_l (0 : Int)) <= INT_MAX) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ (product = (CRTProduct (moduli_l))) ” &&
  “ (1 <= product) ” &&
  “ (product <= 46340) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= result) ” &&
  “ (result < product) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l i result) ” &&
  “ (CRTUnprocessedZero moduli_l i result) ”
  &&  (intArray.full moduli n moduli_l)
  ** (intArray.full remainders n remainders_l)

noncomputable def chinese_remainder_theorem_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  chinese_remainder_theorem_partial_solve_wit_4_pure (programVariables := programVariables) -> chinese_remainder_theorem_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def chinese_remainder_theorem_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (remainders_l : (List Int)) (moduli_l : (List Int)) (n : Int) (remainders : Int) (moduli : Int) (product : Int) (i : Int) (result : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH2 : ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int)))))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (moduli_l)))) (PreH5 : (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l)))) (PreH6 : (1 <= ((@Zlength Int) (moduli_l)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l)) (PreH9 : ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l)) (PreH10 : forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1))) (PreH11 : (1 <= (CRTProduct (moduli_l)))) (PreH12 : ((CRTProduct (moduli_l)) <= 46340)) (PreH13 : (product = (CRTProduct (moduli_l)))) (PreH14 : (1 <= product)) (PreH15 : (product <= 46340)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= result)) (PreH19 : (result < product)) (PreH20 : (CRTConsistentPrefix remainders_l moduli_l i result)) (PreH21 : (CRTUnprocessedZero moduli_l i result)) ,
  (intArray.full moduli n moduli_l)
  ** (intArray.full remainders n remainders_l)
|--
  “ (retval = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int))))) ” &&
  “ ((((Z.quot product (Znth i moduli_l (0 : Int))) * x_v) + ((Znth i moduli_l (0 : Int)) * y_v)) = (Zgcd ((Z.quot product (Znth i moduli_l (0 : Int)))) ((Znth i moduli_l (0 : Int))))) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (moduli_l))) ” &&
  “ (((@Zlength Int) (remainders_l)) = ((@Zlength Int) (moduli_l))) ” &&
  “ (1 <= ((@Zlength Int) (moduli_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) moduli_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) remainders_l) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) remainders_l moduli_l) ” &&
  “ forall (j : Int), forall (k : Int), (((((0 : Int) <= j) ∧ (j < k)) ∧ (k < ((@Zlength Int) (moduli_l)))) -> ((Zgcd (((@Znth Int) (j) (moduli_l) ((0 : Int)))) (((@Znth Int) (k) (moduli_l) ((0 : Int))))) = 1)) ” &&
  “ (1 <= (CRTProduct (moduli_l))) ” &&
  “ ((CRTProduct (moduli_l)) <= 46340) ” &&
  “ (product = (CRTProduct (moduli_l))) ” &&
  “ (1 <= product) ” &&
  “ (product <= 46340) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= result) ” &&
  “ (result < product) ” &&
  “ (CRTConsistentPrefix remainders_l moduli_l i result) ” &&
  “ (CRTUnprocessedZero moduli_l i result) ”
  &&  (((remainders + (i * sizeof(INT)))) # Int |-> ((Znth i remainders_l (0 : Int))))
  ** (intArray.missing_i remainders i (0 : Int) n remainders_l)
  ** (intArray.full moduli n moduli_l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_chinese_remainder_theorem_safety_wit_1 : chinese_remainder_theorem_safety_wit_1 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_2 : chinese_remainder_theorem_safety_wit_2 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_4 : chinese_remainder_theorem_safety_wit_4 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_5 : chinese_remainder_theorem_safety_wit_5 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_6 : chinese_remainder_theorem_safety_wit_6 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_7 : chinese_remainder_theorem_safety_wit_7 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_9 : chinese_remainder_theorem_safety_wit_9 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_10 : chinese_remainder_theorem_safety_wit_10 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_11 : chinese_remainder_theorem_safety_wit_11 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_13 : chinese_remainder_theorem_safety_wit_13 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_14 : chinese_remainder_theorem_safety_wit_14 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_15 : chinese_remainder_theorem_safety_wit_15 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_16 : chinese_remainder_theorem_safety_wit_16 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_17 : chinese_remainder_theorem_safety_wit_17 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_19 : chinese_remainder_theorem_safety_wit_19 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_20 : chinese_remainder_theorem_safety_wit_20 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_21 : chinese_remainder_theorem_safety_wit_21 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_22 : chinese_remainder_theorem_safety_wit_22 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_partial_solve_wit_1 : chinese_remainder_theorem_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_partial_solve_wit_2 : chinese_remainder_theorem_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_partial_solve_wit_3 : chinese_remainder_theorem_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_partial_solve_wit_4 : chinese_remainder_theorem_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_partial_solve_wit_5 : chinese_remainder_theorem_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_3 : chinese_remainder_theorem_safety_wit_3 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_8 : chinese_remainder_theorem_safety_wit_8 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_12 : chinese_remainder_theorem_safety_wit_12 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_safety_wit_18 : chinese_remainder_theorem_safety_wit_18 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_entail_wit_1 : chinese_remainder_theorem_entail_wit_1 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_entail_wit_2 : chinese_remainder_theorem_entail_wit_2 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_entail_wit_3 : chinese_remainder_theorem_entail_wit_3 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_entail_wit_4_1 : chinese_remainder_theorem_entail_wit_4_1 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_entail_wit_4_2 : chinese_remainder_theorem_entail_wit_4_2 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_return_wit_1 : chinese_remainder_theorem_return_wit_1 (programVariables := programVariables)
  proof_of_chinese_remainder_theorem_partial_solve_wit_4_pure : chinese_remainder_theorem_partial_solve_wit_4_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_goal
