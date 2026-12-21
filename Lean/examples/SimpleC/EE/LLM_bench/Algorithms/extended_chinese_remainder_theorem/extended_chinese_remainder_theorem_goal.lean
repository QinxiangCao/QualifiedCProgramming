import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program
import SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance extended_chinese_remainder_theorem_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def extended_chinese_remainder_theorem_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  ((( &( "lcm" ) )) # Int |->_)
  ** (intArray.full residues n residue_values)
  ** ((( &( "answer" ) )) # Int |-> ((Znth (0 : Int) residue_values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "lcm" ) )) # Int |-> ((Znth (0 : Int) modulus_values (0 : Int))))
  ** (intArray.full residues n residue_values)
  ** ((( &( "answer" ) )) # Int |-> ((Znth (0 : Int) residue_values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Znth i modulus_values (0 : Int)) ≠ (INT_MIN)) ∨ (retval ≠ (-1))) ” &&
  “ (retval ≠ (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Znth i modulus_values (0 : Int)) ≠ (INT_MIN)) ∨ (retval ≠ (-1))) ” &&
  “ (retval ≠ (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((((Znth i residue_values (0 : Int)) - answer) ≠ (INT_MIN)) ∨ (retval ≠ (-1))) ” &&
  “ (retval ≠ (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Znth i residue_values (0 : Int)) - answer) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i residue_values (0 : Int)) - answer)) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Znth i residue_values (0 : Int)) - answer) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i residue_values (0 : Int)) - answer)) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Znth i residue_values (0 : Int)) - answer) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= ((Znth i residue_values (0 : Int)) - answer)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((((Znth i residue_values (0 : Int)) - answer) ≠ (INT_MIN)) ∨ (retval ≠ (-1))) ” &&
  “ (retval ≠ (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Znth i residue_values (0 : Int)) - answer) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i residue_values (0 : Int)) - answer)) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Znth i residue_values (0 : Int)) - answer) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i residue_values (0 : Int)) - answer)) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Znth i residue_values (0 : Int)) - answer) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= ((Znth i residue_values (0 : Int)) - answer)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH2 : ((0 : Int) < retval)) (PreH3 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH4 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH6 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH2 : ((0 : Int) < retval)) (PreH3 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH4 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH6 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH7 : (x_v = (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + (retval_2 * lcm)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + (retval_2 * lcm))) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + (retval_2 * lcm)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + (retval_2 * lcm))) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + (retval_2 * lcm)) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= (answer + (retval_2 * lcm))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 * lcm) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval_2 * lcm)) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 * lcm) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval_2 * lcm)) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 * lcm) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= (retval_2 * lcm)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + (retval_2 * lcm)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + (retval_2 * lcm))) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + (retval_2 * lcm)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + (retval_2 * lcm))) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((answer + (retval_2 * lcm)) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= (answer + (retval_2 * lcm))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 * lcm) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval_2 * lcm)) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 * lcm) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval_2 * lcm)) ”
)

noncomputable def extended_chinese_remainder_theorem_safety_wit_21_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((retval_2 * lcm) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_21_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((INT_MIN) <= (retval_2 * lcm)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + (retval_2 * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "x" ) )) # Int |-> (retval_2))
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + (retval_2 * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "lcm" ) )) # Int |-> ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "lcm" ) )) # Int |-> ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "lcm" ) )) # Int |-> ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "lcm" ) )) # Int |-> ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "lcm" ) )) # Int |-> ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + (retval_2 * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "lcm" ) )) # Int |-> ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + (retval_2 * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "lcm" ) )) # Int |-> ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + (retval_2 * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def extended_chinese_remainder_theorem_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((( &( "lcm" ) )) # Int |-> ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + (retval_2 * lcm))))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((combined_modulus) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def extended_chinese_remainder_theorem_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  (intArray.full moduli n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) residue_values (0 : Int))) ” &&
  “ ((Znth (0 : Int) residue_values (0 : Int)) < (Znth (0 : Int) modulus_values (0 : Int))) ” &&
  “ ((0 : Int) < (Znth (0 : Int) modulus_values (0 : Int))) ” &&
  “ ((Znth (0 : Int) modulus_values (0 : Int)) <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values 1 (Znth (0 : Int) residue_values (0 : Int)) (Znth (0 : Int) modulus_values (0 : Int))) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  TT && emp 
|--
  “ (CRTPrefixMeaning residue_values modulus_values 1 (Znth (0 : Int) residue_values (0 : Int)) (Znth (0 : Int) modulus_values (0 : Int))) ” &&
  “ ((Znth (0 : Int) modulus_values (0 : Int)) <= INT_MAX) ” &&
  “ ((0 : Int) < (Znth (0 : Int) modulus_values (0 : Int))) ” &&
  “ ((Znth (0 : Int) residue_values (0 : Int)) < (Znth (0 : Int) modulus_values (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) residue_values (0 : Int))) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  (CRTPrefixMeaning residue_values modulus_values 1 (Znth (0 : Int) residue_values (0 : Int)) (Znth (0 : Int) modulus_values (0 : Int)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  ((Znth (0 : Int) modulus_values (0 : Int)) <= INT_MAX)

noncomputable def extended_chinese_remainder_theorem_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  ((0 : Int) < (Znth (0 : Int) modulus_values (0 : Int)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  ((Znth (0 : Int) residue_values (0 : Int)) < (Znth (0 : Int) modulus_values (0 : Int)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  ((0 : Int) <= (Znth (0 : Int) residue_values (0 : Int)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2) ” &&
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2) ” &&
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int)) ” &&
  “ (x_v = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2) ” &&
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2) ” &&
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int)) ” &&
  “ (x_v = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)

noncomputable def extended_chinese_remainder_theorem_entail_wit_2_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH3 : ((0 : Int) < retval)) (PreH4 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH5 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH6 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH7 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH8 : (x_v = (0 : Int))) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH13 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH14 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH15 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH16 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH17 : (1 <= i)) (PreH18 : (i <= n)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer < lcm)) (PreH21 : ((0 : Int) < lcm)) (PreH22 : (lcm <= INT_MAX)) (PreH23 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))) ” &&
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((0 : Int) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm))) ” &&
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((0 : Int) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH2 : ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) (retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)))) (PreH5 : (retval_2 < (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((answer + ((retval_2 + (Z.quot (Znth i modulus_values (0 : Int)) retval)) * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (answer + (retval_2 * lcm))) ” &&
  “ ((answer + (retval_2 * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((0 : Int) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + (retval_2 * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + (retval_2 * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((answer + (retval_2 * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + (retval_2 * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH12 : (i < n)) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH16 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH17 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH18 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH19 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH20 : (1 <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer < lcm)) (PreH24 : ((0 : Int) < lcm)) (PreH25 : (lcm <= INT_MAX)) (PreH26 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((answer + (retval_2 * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (answer + (retval_2 * lcm))) ” &&
  “ ((answer + (retval_2 * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((0 : Int) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + (retval_2 * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + (retval_2 * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ” &&
  “ ((answer + (retval_2 * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval))) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (CRTPrefixMeaning residue_values modulus_values (i + 1) (answer + (retval_2 * lcm)) (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_entail_wit_3_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH3 : ((lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)) <= INT_MAX)) (PreH4 : (CRTReducedMergeEquation answer lcm ((@Znth Int) (i) (residue_values) ((0 : Int))) ((@Znth Int) (i) (modulus_values) ((0 : Int))) retval_2)) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (ModularMul x_v (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) (Z.quot (Znth i modulus_values (0 : Int)) retval) retval_2)) (PreH7 : ((0 : Int) < retval)) (PreH8 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH9 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH10 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH11 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH12 : (x_v = (0 : Int))) (PreH13 : (i < n)) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH17 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH18 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH19 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH20 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= answer)) (PreH24 : (answer < lcm)) (PreH25 : ((0 : Int) < lcm)) (PreH26 : (lcm <= INT_MAX)) (PreH27 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  ((answer + (retval_2 * lcm)) < (lcm * (Z.quot (Znth i modulus_values (0 : Int)) retval)))

noncomputable def extended_chinese_remainder_theorem_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer < lcm)) (PreH13 : ((0 : Int) < lcm)) (PreH14 : (lcm <= INT_MAX)) (PreH15 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |-> (lcm))
|--
  EX combined_modulus_v : Int,
  “ (ExtendedCRTSystemResult residue_values modulus_values n answer combined_modulus_v) ”
  &&  ((combined_modulus) # Int |-> (combined_modulus_v))
  ** (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer < lcm)) (PreH13 : ((0 : Int) < lcm)) (PreH14 : (lcm <= INT_MAX)) (PreH15 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  TT && emp 
|--
  “ (ExtendedCRTSystemResult residue_values modulus_values n answer lcm) ”
  &&  emp
)

noncomputable def extended_chinese_remainder_theorem_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer < lcm)) (PreH13 : ((0 : Int) < lcm)) (PreH14 : (lcm <= INT_MAX)) (PreH15 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (ExtendedCRTSystemResult residue_values modulus_values n answer lcm)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ (1 <= n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ”
  &&  (((residues + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) residue_values (0 : Int))))
  ** (intArray.missing_i residues (0 : Int) (0 : Int) n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ (1 <= n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ”
  &&  (((moduli + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) modulus_values (0 : Int))))
  ** (intArray.missing_i moduli (0 : Int) (0 : Int) n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer < lcm)) (PreH13 : ((0 : Int) < lcm)) (PreH14 : (lcm <= INT_MAX)) (PreH15 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (((moduli + (i * sizeof(INT)))) # Int |-> ((Znth i modulus_values (0 : Int))))
  ** (intArray.missing_i moduli i (0 : Int) n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer < lcm)) (PreH13 : ((0 : Int) < lcm)) (PreH14 : (lcm <= INT_MAX)) (PreH15 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** ((( &( "gcd" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((Znth i modulus_values (0 : Int)) <= INT_MAX) ” &&
  “ ((0 : Int) < (Znth i modulus_values (0 : Int))) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (lcm >= INT_MIN)) (PreH5 : (answer >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** ((( &( "gcd" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < (Znth i modulus_values (0 : Int))) ” &&
  “ ((Znth i modulus_values (0 : Int)) <= INT_MAX) ”
)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (lcm >= INT_MIN)) (PreH5 : (answer >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** ((( &( "gcd" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < (Znth i modulus_values (0 : Int))) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (lcm >= INT_MIN)) (PreH5 : (answer >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i < n)) (PreH9 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH12 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH13 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH14 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH15 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH16 : (1 <= i)) (PreH17 : (i <= n)) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer < lcm)) (PreH20 : ((0 : Int) < lcm)) (PreH21 : (lcm <= INT_MAX)) (PreH22 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** ((( &( "gcd" ) )) # Int |->_)
  ** ((( &( "y" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((Znth i modulus_values (0 : Int)) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH3 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH5 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH6 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH7 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH8 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH9 : (1 <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer < lcm)) (PreH13 : ((0 : Int) < lcm)) (PreH14 : (lcm <= INT_MAX)) (PreH15 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ ((0 : Int) < (Znth i modulus_values (0 : Int))) ” &&
  “ ((Znth i modulus_values (0 : Int)) <= INT_MAX) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (intArray.full moduli n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  extended_chinese_remainder_theorem_partial_solve_wit_4_pure (programVariables := programVariables) -> extended_chinese_remainder_theorem_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (((moduli + (i * sizeof(INT)))) # Int |-> ((Znth i modulus_values (0 : Int))))
  ** (intArray.missing_i moduli i (0 : Int) n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int)) ” &&
  “ (x_v = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (((moduli + (i * sizeof(INT)))) # Int |-> ((Znth i modulus_values (0 : Int))))
  ** (intArray.missing_i moduli i (0 : Int) n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (((residues + (i * sizeof(INT)))) # Int |-> ((Znth i residue_values (0 : Int))))
  ** (intArray.missing_i residues i (0 : Int) n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Z.quot (Znth i modulus_values (0 : Int)) retval) * 2) <= INT_MAX) ” &&
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) <= INT_MAX) ” &&
  “ (INT_MIN < (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval)) ” &&
  “ (x_v < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (((0 : Int) - (Z.quot (Znth i modulus_values (0 : Int)) retval)) < x_v) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH21 : (i < n)) (PreH22 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH26 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH27 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH28 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH29 : (1 <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= answer)) (PreH32 : (answer < lcm)) (PreH33 : ((0 : Int) < lcm)) (PreH34 : (lcm <= INT_MAX)) (PreH35 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((0 : Int) - (Z.quot (Znth i modulus_values (0 : Int)) retval)) < x_v) ” &&
  “ (x_v < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (INT_MIN < (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval)) ” &&
  “ ((Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) <= INT_MAX) ” &&
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (((Z.quot (Znth i modulus_values (0 : Int)) retval) * 2) <= INT_MAX) ”
)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH21 : (i < n)) (PreH22 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH26 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH27 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH28 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH29 : (1 <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= answer)) (PreH32 : (answer < lcm)) (PreH33 : ((0 : Int) < lcm)) (PreH34 : (lcm <= INT_MAX)) (PreH35 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((0 : Int) - (Z.quot (Znth i modulus_values (0 : Int)) retval)) < x_v) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH21 : (i < n)) (PreH22 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH26 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH27 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH28 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH29 : (1 <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= answer)) (PreH32 : (answer < lcm)) (PreH33 : ((0 : Int) < lcm)) (PreH34 : (lcm <= INT_MAX)) (PreH35 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (x_v < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH21 : (i < n)) (PreH22 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH26 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH27 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH28 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH29 : (1 <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= answer)) (PreH32 : (answer < lcm)) (PreH33 : ((0 : Int) < lcm)) (PreH34 : (lcm <= INT_MAX)) (PreH35 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (INT_MIN < (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval)) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH21 : (i < n)) (PreH22 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH26 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH27 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH28 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH29 : (1 <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= answer)) (PreH32 : (answer < lcm)) (PreH33 : ((0 : Int) < lcm)) (PreH34 : (lcm <= INT_MAX)) (PreH35 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH21 : (i < n)) (PreH22 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH26 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH27 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH28 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH29 : (1 <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= answer)) (PreH32 : (answer < lcm)) (PreH33 : ((0 : Int) < lcm)) (PreH34 : (lcm <= INT_MAX)) (PreH35 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8_pure_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH21 : (i < n)) (PreH22 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH25 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH26 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH27 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH28 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH29 : (1 <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= answer)) (PreH32 : (answer < lcm)) (PreH33 : ((0 : Int) < lcm)) (PreH34 : (lcm <= INT_MAX)) (PreH35 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Z.quot (Znth i modulus_values (0 : Int)) retval) * 2) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int))) (PreH6 : (i < n)) (PreH7 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH10 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH11 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH12 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH13 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer < lcm)) (PreH18 : ((0 : Int) < lcm)) (PreH19 : (lcm <= INT_MAX)) (PreH20 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ (((0 : Int) - (Z.quot (Znth i modulus_values (0 : Int)) retval)) < x_v) ” &&
  “ (x_v < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (INT_MIN < (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval)) ” &&
  “ ((Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) <= INT_MAX) ” &&
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (((Z.quot (Znth i modulus_values (0 : Int)) retval) * 2) <= INT_MAX) ” &&
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  extended_chinese_remainder_theorem_partial_solve_wit_8_pure (programVariables := programVariables) -> extended_chinese_remainder_theorem_partial_solve_wit_8_aux (programVariables := programVariables)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full moduli n modulus_values)
  ** (intArray.full residues n residue_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int)) ” &&
  “ (x_v = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (((residues + (i * sizeof(INT)))) # Int |-> ((Znth i residue_values (0 : Int))))
  ** (intArray.missing_i residues i (0 : Int) n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Z.quot (Znth i modulus_values (0 : Int)) retval) * 2) <= INT_MAX) ” &&
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) <= INT_MAX) ” &&
  “ (INT_MIN < (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval)) ” &&
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (((0 : Int) - (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (0 : Int)) ”
) ∨
(
forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH21 : (x_v = (0 : Int))) (PreH22 : (i < n)) (PreH23 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH27 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH28 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH29 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH30 : (1 <= i)) (PreH31 : (i <= n)) (PreH32 : ((0 : Int) <= answer)) (PreH33 : (answer < lcm)) (PreH34 : ((0 : Int) < lcm)) (PreH35 : (lcm <= INT_MAX)) (PreH36 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((0 : Int) - (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (0 : Int)) ” &&
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (INT_MIN < (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval)) ” &&
  “ ((Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) <= INT_MAX) ” &&
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (((Z.quot (Znth i modulus_values (0 : Int)) retval) * 2) <= INT_MAX) ”
)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH21 : (x_v = (0 : Int))) (PreH22 : (i < n)) (PreH23 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH27 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH28 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH29 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH30 : (1 <= i)) (PreH31 : (i <= n)) (PreH32 : ((0 : Int) <= answer)) (PreH33 : (answer < lcm)) (PreH34 : ((0 : Int) < lcm)) (PreH35 : (lcm <= INT_MAX)) (PreH36 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((0 : Int) - (Z.quot (Znth i modulus_values (0 : Int)) retval)) < (0 : Int)) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH21 : (x_v = (0 : Int))) (PreH22 : (i < n)) (PreH23 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH27 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH28 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH29 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH30 : (1 <= i)) (PreH31 : (i <= n)) (PreH32 : ((0 : Int) <= answer)) (PreH33 : (answer < lcm)) (PreH34 : ((0 : Int) < lcm)) (PreH35 : (lcm <= INT_MAX)) (PreH36 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH21 : (x_v = (0 : Int))) (PreH22 : (i < n)) (PreH23 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH27 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH28 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH29 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH30 : (1 <= i)) (PreH31 : (i <= n)) (PreH32 : ((0 : Int) <= answer)) (PreH33 : (answer < lcm)) (PreH34 : ((0 : Int) < lcm)) (PreH35 : (lcm <= INT_MAX)) (PreH36 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (INT_MIN < (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval)) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH21 : (x_v = (0 : Int))) (PreH22 : (i < n)) (PreH23 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH27 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH28 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH29 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH30 : (1 <= i)) (PreH31 : (i <= n)) (PreH32 : ((0 : Int) <= answer)) (PreH33 : (answer < lcm)) (PreH34 : ((0 : Int) < lcm)) (PreH35 : (lcm <= INT_MAX)) (PreH36 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH21 : (x_v = (0 : Int))) (PreH22 : (i < n)) (PreH23 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH27 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH28 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH29 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH30 : (1 <= i)) (PreH31 : (i <= n)) (PreH32 : ((0 : Int) <= answer)) (PreH33 : (answer < lcm)) (PreH34 : ((0 : Int) < lcm)) (PreH35 : (lcm <= INT_MAX)) (PreH36 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10_pure_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (answer <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (y_v <= INT_MAX)) (PreH6 : (x_v <= INT_MAX)) (PreH7 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) <= INT_MAX)) (PreH8 : (lcm >= INT_MIN)) (PreH9 : (answer >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (y_v >= INT_MIN)) (PreH14 : (x_v >= INT_MIN)) (PreH15 : ((Z.quot (Znth i modulus_values (0 : Int)) retval) >= INT_MIN)) (PreH16 : ((0 : Int) < retval)) (PreH17 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH18 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH19 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH20 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH21 : (x_v = (0 : Int))) (PreH22 : (i < n)) (PreH23 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH26 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH27 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH28 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH29 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH30 : (1 <= i)) (PreH31 : (i <= n)) (PreH32 : ((0 : Int) <= answer)) (PreH33 : (answer < lcm)) (PreH34 : ((0 : Int) < lcm)) (PreH35 : (lcm <= INT_MAX)) (PreH36 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((( &( "reduced_modulus" ) )) # Int |-> ((Z.quot (Znth i modulus_values (0 : Int)) retval)))
  ** ((( &( "x" ) )) # Int |-> (x_v))
  ** ((( &( "y" ) )) # Int |-> (y_v))
  ** ((( &( "gcd" ) )) # Int |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "residues" ) )) # Ptr |-> (residues))
  ** ((( &( "moduli" ) )) # Ptr |-> (moduli))
  ** ((( &( "combined_modulus" ) )) # Ptr |-> (combined_modulus))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "lcm" ) )) # Int |-> (lcm))
  ** ((combined_modulus) # Int |->_)
|--
  “ (((Z.quot (Znth i modulus_values (0 : Int)) retval) * 2) <= INT_MAX) ”

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (residue_values : (List Int)) (modulus_values : (List Int)) (n : Int) (residues : Int) (moduli : Int) (combined_modulus : Int) (i : Int) (answer : Int) (lcm : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : ((0 : Int) < retval)) (PreH2 : (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int)))))) (PreH3 : (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval)) (PreH4 : ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval))) (PreH5 : ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int))) (PreH6 : (x_v = (0 : Int))) (PreH7 : (i < n)) (PreH8 : ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values)) (PreH11 : ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values)) (PreH12 : forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX))) (PreH13 : forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX))) (PreH14 : (ExtendedCRTSystemCompatible residue_values modulus_values n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : ((0 : Int) <= answer)) (PreH18 : (answer < lcm)) (PreH19 : ((0 : Int) < lcm)) (PreH20 : (lcm <= INT_MAX)) (PreH21 : (CRTPrefixMeaning residue_values modulus_values i answer lcm)) ,
  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)
|--
  “ (((0 : Int) - (Z.quot (Znth i modulus_values (0 : Int)) retval)) < x_v) ” &&
  “ (x_v < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (INT_MIN < (Z.quot ((Znth i residue_values (0 : Int)) - answer) retval)) ” &&
  “ ((Z.quot ((Znth i residue_values (0 : Int)) - answer) retval) <= INT_MAX) ” &&
  “ ((0 : Int) < (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ (((Z.quot (Znth i modulus_values (0 : Int)) retval) * 2) <= INT_MAX) ” &&
  “ ((0 : Int) < retval) ” &&
  “ (retval = (Zgcd (lcm) ((Znth i modulus_values (0 : Int))))) ” &&
  “ (((lcm * x_v) + ((Znth i modulus_values (0 : Int)) * y_v)) = retval) ” &&
  “ ((Zabs (x_v)) <= (Z.quot (Znth i modulus_values (0 : Int)) retval)) ” &&
  “ ((Z.rem lcm (Znth i modulus_values (0 : Int))) = (0 : Int)) ” &&
  “ (x_v = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((0 : Int))) modulus_values) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) modulus_values) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) residue_values) ” &&
  “ ((@Forall2 Int Int) (LT.lt (α := Int)) residue_values modulus_values) ” &&
  “ forall (count : Int), (((1 <= count) ∧ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ” &&
  “ forall (index : Int), (((1 <= index) ∧ (index < n)) -> ((2 * (Z.quot ((@Znth Int) (index) (modulus_values) ((0 : Int))) (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Int) (index) (modulus_values) ((0 : Int))))))) <= INT_MAX)) ” &&
  “ (ExtendedCRTSystemCompatible residue_values modulus_values n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer < lcm) ” &&
  “ ((0 : Int) < lcm) ” &&
  “ (lcm <= INT_MAX) ” &&
  “ (CRTPrefixMeaning residue_values modulus_values i answer lcm) ”
  &&  (intArray.full residues n residue_values)
  ** (intArray.full moduli n modulus_values)
  ** ((combined_modulus) # Int |->_)

noncomputable def extended_chinese_remainder_theorem_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  extended_chinese_remainder_theorem_partial_solve_wit_10_pure (programVariables := programVariables) -> extended_chinese_remainder_theorem_partial_solve_wit_10_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_extended_chinese_remainder_theorem_safety_wit_1 : extended_chinese_remainder_theorem_safety_wit_1 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_2 : extended_chinese_remainder_theorem_safety_wit_2 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_3 : extended_chinese_remainder_theorem_safety_wit_3 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_4 : extended_chinese_remainder_theorem_safety_wit_4 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_5 : extended_chinese_remainder_theorem_safety_wit_5 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_6 : extended_chinese_remainder_theorem_safety_wit_6 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_8 : extended_chinese_remainder_theorem_safety_wit_8 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_10 : extended_chinese_remainder_theorem_safety_wit_10 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_11 : extended_chinese_remainder_theorem_safety_wit_11 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_22 : extended_chinese_remainder_theorem_safety_wit_22 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_23 : extended_chinese_remainder_theorem_safety_wit_23 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_24 : extended_chinese_remainder_theorem_safety_wit_24 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_25 : extended_chinese_remainder_theorem_safety_wit_25 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_26 : extended_chinese_remainder_theorem_safety_wit_26 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_27 : extended_chinese_remainder_theorem_safety_wit_27 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_28 : extended_chinese_remainder_theorem_safety_wit_28 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_29 : extended_chinese_remainder_theorem_safety_wit_29 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_30 : extended_chinese_remainder_theorem_safety_wit_30 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_31 : extended_chinese_remainder_theorem_safety_wit_31 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_32 : extended_chinese_remainder_theorem_safety_wit_32 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_33 : extended_chinese_remainder_theorem_safety_wit_33 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_1 : extended_chinese_remainder_theorem_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_2 : extended_chinese_remainder_theorem_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_3 : extended_chinese_remainder_theorem_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_4 : extended_chinese_remainder_theorem_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_5 : extended_chinese_remainder_theorem_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_6 : extended_chinese_remainder_theorem_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_7 : extended_chinese_remainder_theorem_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_8 : extended_chinese_remainder_theorem_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_9 : extended_chinese_remainder_theorem_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_10 : extended_chinese_remainder_theorem_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_7 : extended_chinese_remainder_theorem_safety_wit_7 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_9 : extended_chinese_remainder_theorem_safety_wit_9 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_12 : extended_chinese_remainder_theorem_safety_wit_12 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_13 : extended_chinese_remainder_theorem_safety_wit_13 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_14 : extended_chinese_remainder_theorem_safety_wit_14 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_15 : extended_chinese_remainder_theorem_safety_wit_15 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_16 : extended_chinese_remainder_theorem_safety_wit_16 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_17 : extended_chinese_remainder_theorem_safety_wit_17 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_18 : extended_chinese_remainder_theorem_safety_wit_18 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_19 : extended_chinese_remainder_theorem_safety_wit_19 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_20 : extended_chinese_remainder_theorem_safety_wit_20 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_safety_wit_21 : extended_chinese_remainder_theorem_safety_wit_21 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_1 : extended_chinese_remainder_theorem_entail_wit_1 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_2_1 : extended_chinese_remainder_theorem_entail_wit_2_1 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_2_2 : extended_chinese_remainder_theorem_entail_wit_2_2 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_2_3 : extended_chinese_remainder_theorem_entail_wit_2_3 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_2_4 : extended_chinese_remainder_theorem_entail_wit_2_4 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_3_1 : extended_chinese_remainder_theorem_entail_wit_3_1 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_3_2 : extended_chinese_remainder_theorem_entail_wit_3_2 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_3_3 : extended_chinese_remainder_theorem_entail_wit_3_3 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_entail_wit_3_4 : extended_chinese_remainder_theorem_entail_wit_3_4 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_return_wit_1 : extended_chinese_remainder_theorem_return_wit_1 (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_4_pure : extended_chinese_remainder_theorem_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_8_pure : extended_chinese_remainder_theorem_partial_solve_wit_8_pure (programVariables := programVariables)
  proof_of_extended_chinese_remainder_theorem_partial_solve_wit_10_pure : extended_chinese_remainder_theorem_partial_solve_wit_10_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_goal
