import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P047_1523C_compression_and_expansion_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (last_numbers)))) (PreH2 : (((@Zlength Int) (last_numbers)) <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (last_numbers)))) -> ((1 <= (Znth i last_numbers (0 : Int))) ∧ ((Znth i last_numbers (0 : Int)) <= ((@Zlength Int) (last_numbers)))))) (PreH4 : (Pre last_numbers)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) ,
  ((( &( "total" ) )) # Int |->_)
  ** ((( &( "depth" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full ( &( "stack" ) ) 1005)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** (intArray.full values n last_numbers)
  ** (intArray.undef_full flat (n * n))
  ** (intArray.undef_full lengths n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (last_numbers)))) (PreH2 : (((@Zlength Int) (last_numbers)) <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (last_numbers)))) -> ((1 <= (Znth i last_numbers (0 : Int))) ∧ ((Znth i last_numbers (0 : Int)) <= ((@Zlength Int) (last_numbers)))))) (PreH4 : (Pre last_numbers)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) ,
  ((( &( "depth" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "stack" ) ) 1005)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** (intArray.full values n last_numbers)
  ** (intArray.undef_full flat (n * n))
  ** (intArray.undef_full lengths n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (last_numbers)))) (PreH2 : (((@Zlength Int) (last_numbers)) <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (last_numbers)))) -> ((1 <= (Znth i last_numbers (0 : Int))) ∧ ((Znth i last_numbers (0 : Int)) <= ((@Zlength Int) (last_numbers)))))) (PreH4 : (Pre last_numbers)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) ,
  ((( &( "line" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "depth" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_full ( &( "stack" ) ) 1005)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** (intArray.full values n last_numbers)
  ** (intArray.undef_full flat (n * n))
  ** (intArray.undef_full lengths n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (line < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line <= n)) (PreH11 : ((0 : Int) <= depth)) (PreH12 : (depth <= line)) (PreH13 : (depth = ((@Zlength Int) (active)))) (PreH14 : (CurrentItem items line active)) (PreH15 : (BoundedItem n active)) (PreH16 : (total = ((@Zlength Int) (flat_data)))) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= (line * n))) (PreH19 : (FlatPrefix items line flat_data)) (PreH20 : (LengthsPrefix items line lengths_data)) (PreH21 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.full values n last_numbers)
  ** ((( &( "x" ) )) # Int |-> ((Znth line last_numbers (0 : Int))))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth line last_numbers (0 : Int)) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) <= line)) (PreH11 : (line <= n)) (PreH12 : ((0 : Int) <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (CurrentItem items line active)) (PreH16 : (BoundedItem n active)) (PreH17 : (total = ((@Zlength Int) (flat_data)))) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= (line * n))) (PreH20 : (FlatPrefix items line flat_data)) (PreH21 : (LengthsPrefix items line lengths_data)) (PreH22 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.full values n last_numbers)
  ** ((( &( "x" ) )) # Int |-> ((Znth line last_numbers (0 : Int))))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth line last_numbers (0 : Int)) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) <= line)) (PreH11 : (line <= n)) (PreH12 : ((0 : Int) <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (CurrentItem items line active)) (PreH16 : (BoundedItem n active)) (PreH17 : (total = ((@Zlength Int) (flat_data)))) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= (line * n))) (PreH20 : (FlatPrefix items line flat_data)) (PreH21 : (LengthsPrefix items line lengths_data)) (PreH22 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.mixed_full ( &( "stack" ) ) 1005 ((@replace_Znth (Option Int)) (depth) (((@Option.some Int) (1))) (cells)))
  ** (intArray.full values n last_numbers)
  ** ((( &( "x" ) )) # Int |-> ((Znth line last_numbers (0 : Int))))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ ((depth + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (depth + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth line last_numbers (0 : Int)) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) <= line)) (PreH11 : (line <= n)) (PreH12 : ((0 : Int) <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (CurrentItem items line active)) (PreH16 : (BoundedItem n active)) (PreH17 : (total = ((@Zlength Int) (flat_data)))) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= (line * n))) (PreH20 : (FlatPrefix items line flat_data)) (PreH21 : (LengthsPrefix items line lengths_data)) (PreH22 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.mixed_full ( &( "stack" ) ) 1005 ((@replace_Znth (Option Int)) (depth) (((@Option.some Int) (1))) (cells)))
  ** (intArray.full values n last_numbers)
  ** ((( &( "x" ) )) # Int |-> ((Znth line last_numbers (0 : Int))))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (((Znth (depth - 1) active (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (depth - 1) active (0 : Int)) + 1)) ”
) ∨
(
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (((Znth (depth - 1) active (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (depth - 1) active (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (((Znth (depth - 1) active (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ ((INT_MIN) <= ((Znth (depth - 1) active (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ ((depth - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (depth - 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ False ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (((Znth (depth - 1) active (0 : Int)) + 1) ≠ x)) (PreH2 : (depth ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH13 : (x ≠ 1)) (PreH14 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Int) (active)))) (PreH18 : (PopTarget active target x)) (PreH19 : (BoundedItem n active)) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= (line * n))) (PreH23 : (FlatPrefix items line flat_data)) (PreH24 : (LengthsPrefix items line lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ ((depth - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (depth - 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (((Znth (depth - 1) active (0 : Int)) + 1) ≠ x)) (PreH2 : (depth ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH13 : (x ≠ 1)) (PreH14 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Int) (active)))) (PreH18 : (PopTarget active target x)) (PreH19 : (BoundedItem n active)) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= (line * n))) (PreH23 : (FlatPrefix items line flat_data)) (PreH24 : (LengthsPrefix items line lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (((Znth (depth - 1) active (0 : Int)) + 1) = x)) (PreH2 : (depth ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH13 : (x ≠ 1)) (PreH14 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Int) (active)))) (PreH18 : (PopTarget active target x)) (PreH19 : (BoundedItem n active)) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= (line * n))) (PreH23 : (FlatPrefix items line flat_data)) (PreH24 : (LengthsPrefix items line lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ ((depth - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (depth - 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (((Znth (depth - 1) active (0 : Int)) + 1) = x)) (PreH2 : (depth ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH13 : (x ≠ 1)) (PreH14 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Int) (active)))) (PreH18 : (PopTarget active target x)) (PreH19 : (BoundedItem n active)) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= (line * n))) (PreH23 : (FlatPrefix items line flat_data)) (PreH24 : (LengthsPrefix items line lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : (depth = ((@Zlength Int) (active)))) (PreH14 : (BoundedItem n active)) (PreH15 : (total = ((@Zlength Int) (flat_data)))) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= (line * n))) (PreH18 : (FlatPrefix items line flat_data)) (PreH19 : (LengthsPrefix items line lengths_data)) (PreH20 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.seg lengths (0 : Int) (line + 1) (lengths_data ++ (depth :: (@List.nil Int))))
  ** (intArray.undef_seg lengths (line + 1) n)
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "x" ) )) # Int |->_)
  ** (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : ((line + 1) <= n)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (BoundedItem n active)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before)) (PreH19 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH23 : (((line + 1) * n) <= (n * n))) (PreH24 : (LengthsPrefix items (line + 1) lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth i cells __default) = ((@Option.some Int) ((Znth i active (0 : Int)))))) ,
  (intArray.seg flat (0 : Int) (total + 1) (flat_data ++ ((Znth i active (0 : Int)) :: (@List.nil Int))))
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.undef_seg flat (total + 1) (n * n))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "x" ) )) # Int |->_)
  ** (intArray.full values n last_numbers)
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  “ ((total + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : ((line + 1) <= n)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (BoundedItem n active)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before)) (PreH19 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH23 : (((line + 1) * n) <= (n * n))) (PreH24 : (LengthsPrefix items (line + 1) lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth i cells __default) = ((@Option.some Int) ((Znth i active (0 : Int)))))) ,
  (intArray.seg flat (0 : Int) (total + 1) (flat_data ++ ((Znth i active (0 : Int)) :: (@List.nil Int))))
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.undef_seg flat (total + 1) (n * n))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "x" ) )) # Int |->_)
  ** (intArray.full values n last_numbers)
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : ((line + 1) <= n)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (BoundedItem n active)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before)) (PreH19 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH23 : (((line + 1) * n) <= (n * n))) (PreH24 : (LengthsPrefix items (line + 1) lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth i cells __default) = ((@Option.some Int) ((Znth i active (0 : Int)))))) ,
  (intArray.seg flat (0 : Int) (total + 1) (flat_data ++ ((Znth i active (0 : Int)) :: (@List.nil Int))))
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.undef_seg flat (total + 1) (n * n))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> ((total + 1)))
  ** ((( &( "x" ) )) # Int |->_)
  ** (intArray.full values n last_numbers)
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : ((line + 1) <= n)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (BoundedItem n active)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before)) (PreH19 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH23 : (((line + 1) * n) <= (n * n))) (PreH24 : (LengthsPrefix items (line + 1) lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth i cells __default) = ((@Option.some Int) ((Znth i active (0 : Int)))))) ,
  (intArray.seg flat (0 : Int) (total + 1) (flat_data ++ ((Znth i active (0 : Int)) :: (@List.nil Int))))
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.undef_seg flat (total + 1) (n * n))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> ((total + 1)))
  ** ((( &( "x" ) )) # Int |->_)
  ** (intArray.full values n last_numbers)
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1))) (PreH14 : ((line + 1) <= n)) (PreH15 : (depth = ((@Zlength Int) (active)))) (PreH16 : (BoundedItem n active)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before)) (PreH20 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH21 : (total = ((@Zlength Int) (flat_data)))) (PreH22 : ((0 : Int) <= total)) (PreH23 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH24 : (((line + 1) * n) <= (n * n))) (PreH25 : (LengthsPrefix items (line + 1) lengths_data)) (PreH26 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  “ ((line + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (line + 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1))) (PreH14 : ((line + 1) <= n)) (PreH15 : (depth = ((@Zlength Int) (active)))) (PreH16 : (BoundedItem n active)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before)) (PreH20 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH21 : (total = ((@Zlength Int) (flat_data)))) (PreH22 : ((0 : Int) <= total)) (PreH23 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH24 : (((line + 1) * n) <= (n * n))) (PreH25 : (LengthsPrefix items (line + 1) lengths_data)) (PreH26 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "flat" ) )) # Ptr |-> (flat))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "line" ) )) # Int |-> (line))
  ** ((( &( "depth" ) )) # Int |-> (depth))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (last_numbers)))) (PreH2 : (((@Zlength Int) (last_numbers)) <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (last_numbers)))) -> ((1 <= (Znth i last_numbers (0 : Int))) ∧ ((Znth i last_numbers (0 : Int)) <= ((@Zlength Int) (last_numbers)))))) (PreH4 : (Pre last_numbers)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) ,
  (intArray.undef_full ( &( "stack" ) ) 1005)
  ** (intArray.full values n last_numbers)
  ** (intArray.undef_full flat (n * n))
  ** (intArray.undef_full lengths n)
|--
  EX items : (List (List Int)), EX cells : (List (Option Int)), EX active : (List Int), EX flat_data : (List Int), EX lengths_data : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items) ” &&
  “ (((@Zlength (List Int)) (items)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (active))) ” &&
  “ (CurrentItem items (0 : Int) active) ” &&
  “ (BoundedItem n active) ” &&
  “ ((0 : Int) = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * n)) ” &&
  “ (FlatPrefix items (0 : Int) flat_data) ” &&
  “ (LengthsPrefix items (0 : Int) lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ”
  &&  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) (0 : Int) flat_data)
  ** (intArray.undef_seg flat (0 : Int) (n * n))
  ** (intArray.seg lengths (0 : Int) (0 : Int) lengths_data)
  ** (intArray.undef_seg lengths (0 : Int) n)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (last_numbers)))) (PreH2 : (((@Zlength Int) (last_numbers)) <= 1000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (last_numbers)))) -> ((1 <= (Znth i last_numbers (0 : Int))) ∧ ((Znth i last_numbers (0 : Int)) <= ((@Zlength Int) (last_numbers)))))) (PreH4 : (Pre last_numbers)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) ,
  (intArray.undef_full ( &( "stack" ) ) 1005)
|--
  EX items : (List (List Int)), EX cells : (List (Option Int)), EX active : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items) ” &&
  “ (((@Zlength (List Int)) (items)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (active))) ” &&
  “ (CurrentItem items (0 : Int) active) ” &&
  “ (BoundedItem n active) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * n)) ” &&
  “ (FlatPrefix items (0 : Int) (@List.nil Int)) ” &&
  “ (LengthsPrefix items (0 : Int) (@List.nil Int)) ” &&
  “ (((@Zlength (Option Int)) (cells)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ”
  &&  (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth line last_numbers (0 : Int)) ≠ 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) <= line)) (PreH11 : (line <= n)) (PreH12 : ((0 : Int) <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (CurrentItem items line active)) (PreH16 : (BoundedItem n active)) (PreH17 : (total = ((@Zlength Int) (flat_data)))) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= (line * n))) (PreH20 : (FlatPrefix items line flat_data)) (PreH21 : (LengthsPrefix items line lengths_data)) (PreH22 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int), EX target : (List Int), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) < line) ” &&
  “ (line < n) ” &&
  “ ((Znth line last_numbers (0 : Int)) = ((@Znth Int) (line) (last_numbers) ((0 : Int)))) ” &&
  “ ((Znth line last_numbers (0 : Int)) ≠ 1) ” &&
  “ (target = ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= line) ” &&
  “ (depth = ((@Zlength Int) (active_2))) ” &&
  “ (PopTarget active_2 target (Znth line last_numbers (0 : Int))) ” &&
  “ (BoundedItem n active_2) ” &&
  “ (total = ((@Zlength Int) (flat_data_2))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items_2 line flat_data_2) ” &&
  “ (LengthsPrefix items_2 line lengths_data_2) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ” &&
  “ ((Znth (depth - 1) cells_2 __default) = ((@Option.some Int) ((Znth (depth - 1) active_2 (0 : Int))))) ”
  &&  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active_2 (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells_2)
  ** (intArray.seg flat (0 : Int) total flat_data_2)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data_2)
  ** (intArray.undef_seg lengths line n)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth line last_numbers (0 : Int)) ≠ 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) <= line)) (PreH11 : (line <= n)) (PreH12 : ((0 : Int) <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (CurrentItem items line active)) (PreH16 : (BoundedItem n active)) (PreH17 : (total = ((@Zlength Int) (flat_data)))) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= (line * n))) (PreH20 : (FlatPrefix items line flat_data)) (PreH21 : (LengthsPrefix items line lengths_data)) (PreH22 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) < line) ” &&
  “ (line < n) ” &&
  “ ((Znth line last_numbers (0 : Int)) = ((@Znth Int) (line) (last_numbers) ((0 : Int)))) ” &&
  “ ((Znth line last_numbers (0 : Int)) ≠ 1) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= line) ” &&
  “ (depth = ((@Zlength Int) (active_2))) ” &&
  “ (PopTarget active_2 ((@Znth (List Int)) (line) (items_2) ((@List.nil Int))) (Znth line last_numbers (0 : Int))) ” &&
  “ (BoundedItem n active_2) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items_2 line flat_data) ” &&
  “ (LengthsPrefix items_2 line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ” &&
  “ ((Znth (depth - 1) cells_2 __default) = ((@Option.some Int) ((Znth (depth - 1) active_2 (0 : Int))))) ”
  &&  (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active_2 (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells_2)
)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (depth = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) < line)) (PreH10 : (line < n)) (PreH11 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH12 : (x ≠ 1)) (PreH13 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH14 : (1 <= depth)) (PreH15 : (depth <= line)) (PreH16 : (depth = ((@Zlength Int) (active)))) (PreH17 : (PopTarget active target x)) (PreH18 : (BoundedItem n active)) (PreH19 : (total = ((@Zlength Int) (flat_data)))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= (line * n))) (PreH22 : (FlatPrefix items line flat_data)) (PreH23 : (LengthsPrefix items line lengths_data)) (PreH24 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH26 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (((Znth (depth - 1) active (0 : Int)) + 1) = x) ” &&
  “ (depth ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items) ” &&
  “ (((@Zlength (List Int)) (items)) = n) ” &&
  “ ((0 : Int) < line) ” &&
  “ (line < n) ” &&
  “ (x = ((@Znth Int) (line) (last_numbers) ((0 : Int)))) ” &&
  “ (x ≠ 1) ” &&
  “ (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= line) ” &&
  “ (depth = ((@Zlength Int) (active))) ” &&
  “ (PopTarget active target x) ” &&
  “ (BoundedItem n active) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items line flat_data) ” &&
  “ (LengthsPrefix items line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ” &&
  “ ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int))))) ”
  &&  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (((Znth (depth - 1) active (0 : Int)) + 1) = x)) (PreH2 : (depth ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH13 : (x ≠ 1)) (PreH14 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Int) (active)))) (PreH18 : (PopTarget active target x)) (PreH19 : (BoundedItem n active)) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= (line * n))) (PreH23 : (FlatPrefix items line flat_data)) (PreH24 : (LengthsPrefix items line lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (((Znth (depth - 1) active (0 : Int)) + 1) = x) ” &&
  “ (depth ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items) ” &&
  “ (((@Zlength (List Int)) (items)) = n) ” &&
  “ ((0 : Int) < line) ” &&
  “ (line < n) ” &&
  “ (x = ((@Znth Int) (line) (last_numbers) ((0 : Int)))) ” &&
  “ (x ≠ 1) ” &&
  “ (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= line) ” &&
  “ (depth = ((@Zlength Int) (active))) ” &&
  “ (PopTarget active target x) ” &&
  “ (BoundedItem n active) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items line flat_data) ” &&
  “ (LengthsPrefix items line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ” &&
  “ ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int))))) ”
  &&  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (((Znth (depth - 1) active (0 : Int)) + 1) ≠ x)) (PreH2 : (depth ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH13 : (x ≠ 1)) (PreH14 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Int) (active)))) (PreH18 : (PopTarget active target x)) (PreH19 : (BoundedItem n active)) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= (line * n))) (PreH23 : (FlatPrefix items line flat_data)) (PreH24 : (LengthsPrefix items line lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int), EX target_2 : (List Int), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) < line) ” &&
  “ (line < n) ” &&
  “ (x = ((@Znth Int) (line) (last_numbers) ((0 : Int)))) ” &&
  “ (x ≠ 1) ” &&
  “ (target_2 = ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (1 <= (depth - 1)) ” &&
  “ ((depth - 1) <= line) ” &&
  “ ((depth - 1) = ((@Zlength Int) (active_2))) ” &&
  “ (PopTarget active_2 target_2 x) ” &&
  “ (BoundedItem n active_2) ” &&
  “ (total = ((@Zlength Int) (flat_data_2))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items_2 line flat_data_2) ” &&
  “ (LengthsPrefix items_2 line lengths_data_2) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (depth - 1))) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ” &&
  “ ((Znth ((depth - 1) - 1) cells_2 __default) = ((@Option.some Int) ((Znth ((depth - 1) - 1) active_2 (0 : Int))))) ”
  &&  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + (((depth - 1) - 1) * sizeof(INT)))) # Int |-> ((Znth ((depth - 1) - 1) active_2 (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) ((depth - 1) - 1) (0 : Int) 1005 cells_2)
  ** (intArray.seg flat (0 : Int) total flat_data_2)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data_2)
  ** (intArray.undef_seg lengths line n)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth (depth - 1) active (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth (depth - 1) active (0 : Int)) >= INT_MIN)) (PreH3 : (((Znth (depth - 1) active (0 : Int)) + 1) ≠ x)) (PreH4 : (depth ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (n = ((@Zlength Int) (last_numbers)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH9 : (Pre last_numbers)) (PreH10 : (Spec last_numbers items)) (PreH11 : (((@Zlength (List Int)) (items)) = n)) (PreH12 : ((0 : Int) < line)) (PreH13 : (line < n)) (PreH14 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH15 : (x ≠ 1)) (PreH16 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH17 : (1 <= depth)) (PreH18 : (depth <= line)) (PreH19 : (depth = ((@Zlength Int) (active)))) (PreH20 : (PopTarget active target x)) (PreH21 : (BoundedItem n active)) (PreH22 : (total = ((@Zlength Int) (flat_data)))) (PreH23 : ((0 : Int) <= total)) (PreH24 : (total <= (line * n))) (PreH25 : (FlatPrefix items line flat_data)) (PreH26 : (LengthsPrefix items line lengths_data)) (PreH27 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH29 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> ((Znth (depth - 1) active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) < line) ” &&
  “ (line < n) ” &&
  “ (x = ((@Znth Int) (line) (last_numbers) ((0 : Int)))) ” &&
  “ (x ≠ 1) ” &&
  “ (1 <= (depth - 1)) ” &&
  “ ((depth - 1) <= line) ” &&
  “ ((depth - 1) = ((@Zlength Int) (active_2))) ” &&
  “ (PopTarget active_2 ((@Znth (List Int)) (line) (items_2) ((@List.nil Int))) x) ” &&
  “ (BoundedItem n active_2) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items_2 line flat_data) ” &&
  “ (LengthsPrefix items_2 line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (depth - 1))) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ” &&
  “ ((Znth ((depth - 1) - 1) cells_2 __default) = ((@Option.some Int) ((Znth ((depth - 1) - 1) active_2 (0 : Int))))) ”
  &&  (((( &( "stack" ) ) + (((depth - 1) - 1) * sizeof(INT)))) # Int |-> ((Znth ((depth - 1) - 1) active_2 (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) ((depth - 1) - 1) (0 : Int) 1005 cells_2)
)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth line last_numbers (0 : Int)) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) <= line)) (PreH11 : (line <= n)) (PreH12 : ((0 : Int) <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (CurrentItem items line active)) (PreH16 : (BoundedItem n active)) (PreH17 : (total = ((@Zlength Int) (flat_data)))) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= (line * n))) (PreH20 : (FlatPrefix items line flat_data)) (PreH21 : (LengthsPrefix items line lengths_data)) (PreH22 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.mixed_full ( &( "stack" ) ) 1005 ((@replace_Znth (Option Int)) (depth) (((@Option.some Int) (1))) (cells)))
  ** (intArray.full values n last_numbers)
  ** ((( &( "x" ) )) # Int |-> ((Znth line last_numbers (0 : Int))))
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line < n) ” &&
  “ (active_2 = ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (1 <= (depth + 1)) ” &&
  “ ((depth + 1) <= (line + 1)) ” &&
  “ ((depth + 1) = ((@Zlength Int) (active_2))) ” &&
  “ (BoundedItem n active_2) ” &&
  “ (total = ((@Zlength Int) (flat_data_2))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items_2 line flat_data_2) ” &&
  “ (LengthsPrefix items_2 line lengths_data_2) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (depth + 1))) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ”
  &&  ((( &( "x" ) )) # Int |->_)
  ** (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells_2)
  ** (intArray.seg flat (0 : Int) total flat_data_2)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data_2)
  ** (intArray.undef_seg lengths line n)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth line last_numbers (0 : Int)) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) <= line)) (PreH11 : (line <= n)) (PreH12 : ((0 : Int) <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (CurrentItem items line active)) (PreH16 : (BoundedItem n active)) (PreH17 : (total = ((@Zlength Int) (flat_data)))) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= (line * n))) (PreH20 : (FlatPrefix items line flat_data)) (PreH21 : (LengthsPrefix items line lengths_data)) (PreH22 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  TT && emp 
|--
  EX items_2 : (List (List Int)),
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = ((@Zlength Int) (last_numbers))) ” &&
  “ (1 <= (((@Zlength Int) (active)) + 1)) ” &&
  “ ((((@Zlength Int) (active)) + 1) <= (line + 1)) ” &&
  “ ((((@Zlength Int) (active)) + 1) = ((@Zlength Int) (((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))))) ” &&
  “ (BoundedItem ((@Zlength Int) (last_numbers)) ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (FlatPrefix items_2 line flat_data) ” &&
  “ (LengthsPrefix items_2 line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (((@Zlength Int) (active))) (((@Option.some Int) (1))) (cells)))) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (active)) + 1))) -> ((Znth k ((@replace_Znth (Option Int)) (((@Zlength Int) (active))) (((@Option.some Int) (1))) (cells)) __default) = ((@Option.some Int) ((Znth k ((@Znth (List Int)) (line) (items_2) ((@List.nil Int))) (0 : Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (((Znth (depth - 1) active (0 : Int)) + 1) = x)) (PreH2 : (depth ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) < line)) (PreH11 : (line < n)) (PreH12 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH13 : (x ≠ 1)) (PreH14 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH15 : (1 <= depth)) (PreH16 : (depth <= line)) (PreH17 : (depth = ((@Zlength Int) (active)))) (PreH18 : (PopTarget active target x)) (PreH19 : (BoundedItem n active)) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= (line * n))) (PreH23 : (FlatPrefix items line flat_data)) (PreH24 : (LengthsPrefix items line lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> (x))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line < n) ” &&
  “ (active_2 = ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= (line + 1)) ” &&
  “ (depth = ((@Zlength Int) (active_2))) ” &&
  “ (BoundedItem n active_2) ” &&
  “ (total = ((@Zlength Int) (flat_data_2))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items_2 line flat_data_2) ” &&
  “ (LengthsPrefix items_2 line lengths_data_2) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ”
  &&  ((( &( "x" ) )) # Int |->_)
  ** (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells_2)
  ** (intArray.seg flat (0 : Int) total flat_data_2)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data_2)
  ** (intArray.undef_seg lengths line n)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (target : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (x : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (((Znth (depth - 1) active (0 : Int)) + 1) = x)) (PreH4 : (depth ≠ (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (n = ((@Zlength Int) (last_numbers)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH9 : (Pre last_numbers)) (PreH10 : (Spec last_numbers items)) (PreH11 : (((@Zlength (List Int)) (items)) = n)) (PreH12 : ((0 : Int) < line)) (PreH13 : (line < n)) (PreH14 : (x = ((@Znth Int) (line) (last_numbers) ((0 : Int))))) (PreH15 : (x ≠ 1)) (PreH16 : (target = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH17 : (1 <= depth)) (PreH18 : (depth <= line)) (PreH19 : (depth = ((@Zlength Int) (active)))) (PreH20 : (PopTarget active target x)) (PreH21 : (BoundedItem n active)) (PreH22 : (total = ((@Zlength Int) (flat_data)))) (PreH23 : ((0 : Int) <= total)) (PreH24 : (total <= (line * n))) (PreH25 : (FlatPrefix items line flat_data)) (PreH26 : (LengthsPrefix items line lengths_data)) (PreH27 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH29 : ((Znth (depth - 1) cells __default) = ((@Option.some Int) ((Znth (depth - 1) active (0 : Int)))))) ,
  (((( &( "stack" ) ) + ((depth - 1) * sizeof(INT)))) # Int |-> (x))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) (depth - 1) (0 : Int) 1005 cells)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line < n) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= (line + 1)) ” &&
  “ (depth = ((@Zlength Int) (((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))))) ” &&
  “ (BoundedItem n ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items_2 line flat_data) ” &&
  “ (LengthsPrefix items_2 line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k ((@Znth (List Int)) (line) (items_2) ((@List.nil Int))) (0 : Int)))))) ”
  &&  (intArray.mixed_full ( &( "stack" ) ) 1005 cells_2)
)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : (depth = ((@Zlength Int) (active)))) (PreH14 : (BoundedItem n active)) (PreH15 : (total = ((@Zlength Int) (flat_data)))) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= (line * n))) (PreH18 : (FlatPrefix items line flat_data)) (PreH19 : (LengthsPrefix items line lengths_data)) (PreH20 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.seg lengths (0 : Int) (line + 1) (lengths_data ++ (depth :: (@List.nil Int))))
  ** (intArray.undef_seg lengths (line + 1) n)
  ** (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int), EX flat_before : (List Int), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line < n) ” &&
  “ (active_2 = ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= (line + 1)) ” &&
  “ ((line + 1) <= n) ” &&
  “ (depth = ((@Zlength Int) (active_2))) ” &&
  “ (BoundedItem n active_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= depth) ” &&
  “ (FlatPrefix items_2 line flat_before) ” &&
  “ (flat_data_2 = (flat_before ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (active_2)))) ” &&
  “ (total = ((@Zlength Int) (flat_data_2))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ ((total + (depth - (0 : Int))) <= ((line + 1) * n)) ” &&
  “ (((line + 1) * n) <= (n * n)) ” &&
  “ (LengthsPrefix items_2 (line + 1) lengths_data_2) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ”
  &&  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells_2)
  ** (intArray.seg flat (0 : Int) total flat_data_2)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data_2)
  ** (intArray.undef_seg lengths (line + 1) n)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : (depth = ((@Zlength Int) (active)))) (PreH14 : (BoundedItem n active)) (PreH15 : (total = ((@Zlength Int) (flat_data)))) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= (line * n))) (PreH18 : (FlatPrefix items line flat_data)) (PreH19 : (LengthsPrefix items line lengths_data)) (PreH20 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  TT && emp 
|--
  EX items_2 : (List (List Int)), EX flat_before : (List Int),
  “ (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (((@Znth (List Int)) (line) (items_2) ((@List.nil Int))))))) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = ((@Zlength Int) (last_numbers))) ” &&
  “ ((line + 1) <= ((@Zlength Int) (last_numbers))) ” &&
  “ (((@Zlength Int) (active)) = ((@Zlength Int) (((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))))) ” &&
  “ (BoundedItem ((@Zlength Int) (last_numbers)) ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (active))) ” &&
  “ (FlatPrefix items_2 line flat_before) ” &&
  “ (((@Zlength Int) (flat_data)) = ((@Zlength Int) ((flat_before ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (((@Znth (List Int)) (line) (items_2) ((@List.nil Int))))))))) ” &&
  “ ((((@Zlength Int) (flat_data)) + (((@Zlength Int) (active)) - (0 : Int))) <= ((line + 1) * ((@Zlength Int) (last_numbers)))) ” &&
  “ (((line + 1) * ((@Zlength Int) (last_numbers))) <= (((@Zlength Int) (last_numbers)) * ((@Zlength Int) (last_numbers)))) ” &&
  “ (LengthsPrefix items_2 (line + 1) (lengths_data ++ (((@Zlength Int) (active)) :: (@List.nil Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (active)))) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k ((@Znth (List Int)) (line) (items_2) ((@List.nil Int))) (0 : Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i < depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1))) (PreH14 : ((line + 1) <= n)) (PreH15 : (depth = ((@Zlength Int) (active)))) (PreH16 : (BoundedItem n active)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before)) (PreH20 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH21 : (total = ((@Zlength Int) (flat_data)))) (PreH22 : ((0 : Int) <= total)) (PreH23 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH24 : (((line + 1) * n) <= (n * n))) (PreH25 : (LengthsPrefix items (line + 1) lengths_data)) (PreH26 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int), EX flat_before_2 : (List Int), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line < n) ” &&
  “ (active_2 = ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= (line + 1)) ” &&
  “ ((line + 1) <= n) ” &&
  “ (depth = ((@Zlength Int) (active_2))) ” &&
  “ (BoundedItem n active_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < depth) ” &&
  “ (FlatPrefix items_2 line flat_before_2) ” &&
  “ (flat_data_2 = (flat_before_2 ++ ((@sublist Int) ((0 : Int)) (i) (active_2)))) ” &&
  “ (total = ((@Zlength Int) (flat_data_2))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ ((total + (depth - i)) <= ((line + 1) * n)) ” &&
  “ (((line + 1) * n) <= (n * n)) ” &&
  “ (LengthsPrefix items_2 (line + 1) lengths_data_2) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ” &&
  “ ((Znth i cells_2 __default) = ((@Option.some Int) ((Znth i active_2 (0 : Int))))) ”
  &&  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i active_2 (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) i (0 : Int) 1005 cells_2)
  ** (intArray.seg flat (0 : Int) total flat_data_2)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data_2)
  ** (intArray.undef_seg lengths (line + 1) n)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : ((line + 1) <= n)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (BoundedItem n active)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before)) (PreH19 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH23 : (((line + 1) * n) <= (n * n))) (PreH24 : (LengthsPrefix items (line + 1) lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth i cells __default) = ((@Option.some Int) ((Znth i active (0 : Int)))))) ,
  (intArray.seg flat (0 : Int) (total + 1) (flat_data ++ ((Znth i active (0 : Int)) :: (@List.nil Int))))
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.undef_seg flat (total + 1) (n * n))
  ** (intArray.full values n last_numbers)
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int), EX flat_before_2 : (List Int), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line < n) ” &&
  “ (active_2 = ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= (line + 1)) ” &&
  “ ((line + 1) <= n) ” &&
  “ (depth = ((@Zlength Int) (active_2))) ” &&
  “ (BoundedItem n active_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= depth) ” &&
  “ (FlatPrefix items_2 line flat_before_2) ” &&
  “ (flat_data_2 = (flat_before_2 ++ ((@sublist Int) ((0 : Int)) ((i + 1)) (active_2)))) ” &&
  “ ((total + 1) = ((@Zlength Int) (flat_data_2))) ” &&
  “ ((0 : Int) <= (total + 1)) ” &&
  “ (((total + 1) + (depth - (i + 1))) <= ((line + 1) * n)) ” &&
  “ (((line + 1) * n) <= (n * n)) ” &&
  “ (LengthsPrefix items_2 (line + 1) lengths_data_2) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ”
  &&  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells_2)
  ** (intArray.seg flat (0 : Int) (total + 1) flat_data_2)
  ** (intArray.undef_seg flat (total + 1) (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data_2)
  ** (intArray.undef_seg lengths (line + 1) n)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : ((line + 1) <= n)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (BoundedItem n active)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before)) (PreH19 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH23 : (((line + 1) * n) <= (n * n))) (PreH24 : (LengthsPrefix items (line + 1) lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth i cells __default) = ((@Option.some Int) ((Znth i active (0 : Int)))))) ,
  TT && emp 
|--
  EX items_2 : (List (List Int)), EX flat_before_2 : (List Int),
  “ (((flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))) ++ ((Znth i ((@Znth (List Int)) (line) (items) ((@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (flat_before_2 ++ ((@sublist Int) ((0 : Int)) ((i + 1)) (((@Znth (List Int)) (line) (items_2) ((@List.nil Int))))))) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = ((@Zlength Int) (last_numbers))) ” &&
  “ (((@Zlength Int) (active)) = ((@Zlength Int) (((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))))) ” &&
  “ (BoundedItem ((@Zlength Int) (last_numbers)) ((@Znth (List Int)) (line) (items_2) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (active))) ” &&
  “ (FlatPrefix items_2 line flat_before_2) ” &&
  “ ((((@Zlength Int) (flat_data)) + 1) = ((@Zlength Int) ((flat_before_2 ++ ((@sublist Int) ((0 : Int)) ((i + 1)) (((@Znth (List Int)) (line) (items_2) ((@List.nil Int))))))))) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (flat_data)) + 1)) ” &&
  “ (((((@Zlength Int) (flat_data)) + 1) + (((@Zlength Int) (active)) - (i + 1))) <= ((line + 1) * ((@Zlength Int) (last_numbers)))) ” &&
  “ (LengthsPrefix items_2 (line + 1) lengths_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (active)))) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k ((@Znth (List Int)) (line) (items_2) ((@List.nil Int))) (0 : Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1))) (PreH14 : ((line + 1) <= n)) (PreH15 : (depth = ((@Zlength Int) (active)))) (PreH16 : (BoundedItem n active)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before)) (PreH20 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH21 : (total = ((@Zlength Int) (flat_data)))) (PreH22 : ((0 : Int) <= total)) (PreH23 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH24 : (((line + 1) * n) <= (n * n))) (PreH25 : (LengthsPrefix items (line + 1) lengths_data)) (PreH26 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  EX items_2 : (List (List Int)), EX cells_2 : (List (Option Int)), EX active_2 : (List Int), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ ((0 : Int) <= (line + 1)) ” &&
  “ ((line + 1) <= n) ” &&
  “ ((0 : Int) <= depth) ” &&
  “ (depth <= (line + 1)) ” &&
  “ (depth = ((@Zlength Int) (active_2))) ” &&
  “ (CurrentItem items_2 (line + 1) active_2) ” &&
  “ (BoundedItem n active_2) ” &&
  “ (total = ((@Zlength Int) (flat_data_2))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= ((line + 1) * n)) ” &&
  “ (FlatPrefix items_2 (line + 1) flat_data_2) ” &&
  “ (LengthsPrefix items_2 (line + 1) lengths_data_2) ” &&
  “ (((@Zlength (Option Int)) (cells_2)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells_2 __default) = ((@Option.some Int) ((Znth k active_2 (0 : Int)))))) ”
  &&  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells_2)
  ** (intArray.seg flat (0 : Int) total flat_data_2)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data_2)
  ** (intArray.undef_seg lengths (line + 1) n)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= depth)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line < n)) (PreH11 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH12 : (1 <= depth)) (PreH13 : (depth <= (line + 1))) (PreH14 : ((line + 1) <= n)) (PreH15 : (depth = ((@Zlength Int) (active)))) (PreH16 : (BoundedItem n active)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= depth)) (PreH19 : (FlatPrefix items line flat_before)) (PreH20 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH21 : (total = ((@Zlength Int) (flat_data)))) (PreH22 : ((0 : Int) <= total)) (PreH23 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH24 : (((line + 1) * n) <= (n * n))) (PreH25 : (LengthsPrefix items (line + 1) lengths_data)) (PreH26 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  TT && emp 
|--
  EX items_2 : (List (List Int)),
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = ((@Zlength Int) (last_numbers))) ” &&
  “ ((0 : Int) <= (line + 1)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (active))) ” &&
  “ (CurrentItem items_2 (line + 1) active) ” &&
  “ (BoundedItem ((@Zlength Int) (last_numbers)) active) ” &&
  “ (((@Zlength Int) (flat_data)) <= ((line + 1) * ((@Zlength Int) (last_numbers)))) ” &&
  “ (FlatPrefix items_2 (line + 1) (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active)))) ” &&
  “ (LengthsPrefix items_2 (line + 1) lengths_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (active)))) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (line >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line <= n)) (PreH11 : ((0 : Int) <= depth)) (PreH12 : (depth <= line)) (PreH13 : (depth = ((@Zlength Int) (active)))) (PreH14 : (CurrentItem items line active)) (PreH15 : (BoundedItem n active)) (PreH16 : (total = ((@Zlength Int) (flat_data)))) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= (line * n))) (PreH19 : (FlatPrefix items line flat_data)) (PreH20 : (LengthsPrefix items line lengths_data)) (PreH21 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  ((( &( "depth" ) )) # Int |-> (depth))
  ** (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  EX items_2 : (List (List Int)), EX flat_data_2 : (List Int), EX lengths_data_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = n) ” &&
  “ (flat_data_2 = (List.flatten (items_2))) ” &&
  “ (total = ((@Zlength Int) (flat_data_2))) ” &&
  “ (((@Zlength Int) (lengths_data_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k lengths_data_2 (0 : Int)) = ((@Zlength Int) ((Znth k items_2 __default_2))))) ”
  &&  ((( &( "depth" ) )) # Int |->_)
  ** (intArray.full values n last_numbers)
  ** (intArray.undef_full ( &( "stack" ) ) 1005)
  ** (intArray.full flat total flat_data_2)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.full lengths n lengths_data_2)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (line >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line <= n)) (PreH11 : ((0 : Int) <= depth)) (PreH12 : (depth <= line)) (PreH13 : (depth = ((@Zlength Int) (active)))) (PreH14 : (CurrentItem items line active)) (PreH15 : (BoundedItem n active)) (PreH16 : (total = ((@Zlength Int) (flat_data)))) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= (line * n))) (PreH19 : (FlatPrefix items line flat_data)) (PreH20 : (LengthsPrefix items line lengths_data)) (PreH21 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  TT && emp 
|--
  EX items_2 : (List (List Int)),
  “ (flat_data = (List.flatten (items_2))) ” &&
  “ (Spec last_numbers items_2) ” &&
  “ (((@Zlength (List Int)) (items_2)) = ((@Zlength Int) (last_numbers))) ” &&
  “ (((@Zlength Int) (flat_data)) = ((@Zlength Int) ((List.flatten (items_2))))) ” &&
  “ (((@Zlength Int) (lengths_data)) = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (last_numbers)))) -> ((Znth k lengths_data (0 : Int)) = ((@Zlength Int) ((Znth k items_2 __default_2))))) ”
  &&  emp
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (flat_data : (List Int)) (lengths_data : (List Int)) (total : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : (Spec last_numbers items)) (PreH5 : (((@Zlength (List Int)) (items)) = n)) (PreH6 : (flat_data = (List.flatten (items)))) (PreH7 : (total = ((@Zlength Int) (flat_data)))) (PreH8 : (((@Zlength Int) (lengths_data)) = n)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k lengths_data (0 : Int)) = ((@Zlength Int) ((Znth k items __default)))))) ,
  (intArray.full values n last_numbers)
  ** (intArray.full flat total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.full lengths n lengths_data)
|--
  EX result : (List (List Int)), EX lengths_data_2 : (List Int),
  “ (Spec last_numbers result) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((Znth i lengths_data_2 (0 : Int)) = ((@Zlength Int) ((Znth i result __default))))) ” &&
  “ (total = ((@Zlength Int) ((List.flatten (result))))) ”
  &&  (intArray.full values n last_numbers)
  ** (intArray.full flat ((@Zlength Int) ((List.flatten (result)))) (List.flatten (result)))
  ** (intArray.undef_seg flat ((@Zlength Int) ((List.flatten (result)))) (n * n))
  ** (intArray.full lengths n lengths_data_2)
) ∨
(
forall (last_numbers : (List Int)) (n : Int) (flat : Int) (items : (List (List Int))) (flat_data : (List Int)) (lengths_data : (List Int)) (total : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : (Spec last_numbers items)) (PreH5 : (((@Zlength (List Int)) (items)) = n)) (PreH6 : (flat_data = (List.flatten (items)))) (PreH7 : (total = ((@Zlength Int) (flat_data)))) (PreH8 : (((@Zlength Int) (lengths_data)) = n)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k lengths_data (0 : Int)) = ((@Zlength Int) ((Znth k items __default)))))) ,
  (intArray.full flat total flat_data)
  ** (intArray.undef_seg flat total (n * n))
|--
  EX result : (List (List Int)),
  “ (Spec last_numbers result) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((Znth i lengths_data (0 : Int)) = ((@Zlength Int) ((Znth i result __default))))) ” &&
  “ (total = ((@Zlength Int) ((List.flatten (result))))) ”
  &&  (intArray.full flat ((@Zlength Int) ((List.flatten (result)))) (List.flatten (result)))
  ** (intArray.undef_seg flat ((@Zlength Int) ((List.flatten (result)))) (n * n))
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (line < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (n = ((@Zlength Int) (last_numbers)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH6 : (Pre last_numbers)) (PreH7 : (Spec last_numbers items)) (PreH8 : (((@Zlength (List Int)) (items)) = n)) (PreH9 : ((0 : Int) <= line)) (PreH10 : (line <= n)) (PreH11 : ((0 : Int) <= depth)) (PreH12 : (depth <= line)) (PreH13 : (depth = ((@Zlength Int) (active)))) (PreH14 : (CurrentItem items line active)) (PreH15 : (BoundedItem n active)) (PreH16 : (total = ((@Zlength Int) (flat_data)))) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= (line * n))) (PreH19 : (FlatPrefix items line flat_data)) (PreH20 : (LengthsPrefix items line lengths_data)) (PreH21 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (line < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items) ” &&
  “ (((@Zlength (List Int)) (items)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line <= n) ” &&
  “ ((0 : Int) <= depth) ” &&
  “ (depth <= line) ” &&
  “ (depth = ((@Zlength Int) (active))) ” &&
  “ (CurrentItem items line active) ” &&
  “ (BoundedItem n active) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items line flat_data) ” &&
  “ (LengthsPrefix items line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ”
  &&  (((values + (line * sizeof(INT)))) # Int |-> ((Znth line last_numbers (0 : Int))))
  ** (intArray.missing_i values line (0 : Int) n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth line last_numbers (0 : Int)) = 1)) (PreH2 : (line < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (n = ((@Zlength Int) (last_numbers)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH7 : (Pre last_numbers)) (PreH8 : (Spec last_numbers items)) (PreH9 : (((@Zlength (List Int)) (items)) = n)) (PreH10 : ((0 : Int) <= line)) (PreH11 : (line <= n)) (PreH12 : ((0 : Int) <= depth)) (PreH13 : (depth <= line)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (CurrentItem items line active)) (PreH16 : (BoundedItem n active)) (PreH17 : (total = ((@Zlength Int) (flat_data)))) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= (line * n))) (PreH20 : (FlatPrefix items line flat_data)) (PreH21 : (LengthsPrefix items line lengths_data)) (PreH22 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ ((Znth line last_numbers (0 : Int)) = 1) ” &&
  “ (line < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items) ” &&
  “ (((@Zlength (List Int)) (items)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line <= n) ” &&
  “ ((0 : Int) <= depth) ” &&
  “ (depth <= line) ” &&
  “ (depth = ((@Zlength Int) (active))) ” &&
  “ (CurrentItem items line active) ” &&
  “ (BoundedItem n active) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items line flat_data) ” &&
  “ (LengthsPrefix items line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ”
  &&  (((( &( "stack" ) ) + (depth * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i ( &( "stack" ) ) depth (0 : Int) 1005 cells)
  ** (intArray.full values n last_numbers)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : (depth = ((@Zlength Int) (active)))) (PreH14 : (BoundedItem n active)) (PreH15 : (total = ((@Zlength Int) (flat_data)))) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= (line * n))) (PreH18 : (FlatPrefix items line flat_data)) (PreH19 : (LengthsPrefix items line lengths_data)) (PreH20 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) ,
  (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)
  ** (intArray.undef_seg lengths line n)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items) ” &&
  “ (((@Zlength (List Int)) (items)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line < n) ” &&
  “ (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= (line + 1)) ” &&
  “ (depth = ((@Zlength Int) (active))) ” &&
  “ (BoundedItem n active) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (line * n)) ” &&
  “ (FlatPrefix items line flat_data) ” &&
  “ (LengthsPrefix items line lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ”
  &&  (((lengths + (line * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg lengths (line + 1) n)
  ** (intArray.full values n last_numbers)
  ** (intArray.mixed_full ( &( "stack" ) ) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) line lengths_data)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (last_numbers : (List Int)) (values : Int) (n : Int) (flat : Int) (lengths : Int) (items : (List (List Int))) (cells : (List (Option Int))) (active : (List Int)) (flat_before : (List Int)) (flat_data : (List Int)) (lengths_data : (List Int)) (line : Int) (depth : Int) (i : Int) (total : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (n = ((@Zlength Int) (last_numbers)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n)))) (PreH5 : (Pre last_numbers)) (PreH6 : (Spec last_numbers items)) (PreH7 : (((@Zlength (List Int)) (items)) = n)) (PreH8 : ((0 : Int) <= line)) (PreH9 : (line < n)) (PreH10 : (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int))))) (PreH11 : (1 <= depth)) (PreH12 : (depth <= (line + 1))) (PreH13 : ((line + 1) <= n)) (PreH14 : (depth = ((@Zlength Int) (active)))) (PreH15 : (BoundedItem n active)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < depth)) (PreH18 : (FlatPrefix items line flat_before)) (PreH19 : (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active))))) (PreH20 : (total = ((@Zlength Int) (flat_data)))) (PreH21 : ((0 : Int) <= total)) (PreH22 : ((total + (depth - i)) <= ((line + 1) * n))) (PreH23 : (((line + 1) * n) <= (n * n))) (PreH24 : (LengthsPrefix items (line + 1) lengths_data)) (PreH25 : (((@Zlength (Option Int)) (cells)) = 1005)) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int))))))) (PreH27 : ((Znth i cells __default) = ((@Option.some Int) ((Znth i active (0 : Int)))))) ,
  (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) i (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.undef_seg flat total (n * n))
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (n = ((@Zlength Int) (last_numbers))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= ((@Znth Int) (k) (last_numbers) ((0 : Int)))) ∧ (((@Znth Int) (k) (last_numbers) ((0 : Int))) <= n))) ” &&
  “ (Pre last_numbers) ” &&
  “ (Spec last_numbers items) ” &&
  “ (((@Zlength (List Int)) (items)) = n) ” &&
  “ ((0 : Int) <= line) ” &&
  “ (line < n) ” &&
  “ (active = ((@Znth (List Int)) (line) (items) ((@List.nil Int)))) ” &&
  “ (1 <= depth) ” &&
  “ (depth <= (line + 1)) ” &&
  “ ((line + 1) <= n) ” &&
  “ (depth = ((@Zlength Int) (active))) ” &&
  “ (BoundedItem n active) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < depth) ” &&
  “ (FlatPrefix items line flat_before) ” &&
  “ (flat_data = (flat_before ++ ((@sublist Int) ((0 : Int)) (i) (active)))) ” &&
  “ (total = ((@Zlength Int) (flat_data))) ” &&
  “ ((0 : Int) <= total) ” &&
  “ ((total + (depth - i)) <= ((line + 1) * n)) ” &&
  “ (((line + 1) * n) <= (n * n)) ” &&
  “ (LengthsPrefix items (line + 1) lengths_data) ” &&
  “ (((@Zlength (Option Int)) (cells)) = 1005) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < depth)) -> ((Znth k cells __default) = ((@Option.some Int) ((Znth k active (0 : Int)))))) ” &&
  “ ((Znth i cells __default) = ((@Option.some Int) ((Znth i active (0 : Int))))) ”
  &&  (((flat + (total * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg flat (total + 1) (n * n))
  ** (intArray.full values n last_numbers)
  ** (((( &( "stack" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i active (0 : Int))))
  ** (intArray.mixed_missing_i ( &( "stack" ) ) i (0 : Int) 1005 cells)
  ** (intArray.seg flat (0 : Int) total flat_data)
  ** (intArray.seg lengths (0 : Int) (line + 1) lengths_data)
  ** (intArray.undef_seg lengths (line + 1) n)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_goal
