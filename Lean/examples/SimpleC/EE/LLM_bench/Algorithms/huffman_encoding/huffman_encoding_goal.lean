import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program
import SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program
open SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance huffman_encoding_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def huffman_cost_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Int) (weights_l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "work" ) ) 8)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full weights n weights_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def huffman_cost_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  (intArray.seg ( &( "work" ) ) (0 : Int) (i + 1) (copied ++ ((Znth i weights_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "work" ) ) (i + 1) n)
  ** (intArray.full weights n weights_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def huffman_cost_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  (intArray.seg ( &( "work" ) ) (0 : Int) (i + 1) (copied ++ ((Znth i weights_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "work" ) ) (i + 1) n)
  ** (intArray.full weights n weights_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  ((( &( "total" ) )) # Int |->_)
  ** ((( &( "active" ) )) # Int |-> (n))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "work" ) ) (0 : Int) i copied)
  ** (intArray.undef_seg ( &( "work" ) ) i n)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def huffman_cost_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Int) (weights_l)) = n)) (PreH4 : (((@Zlength Int) (work_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (1 <= active)) (PreH8 : (active <= n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 56000)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : (HuffmanProgress weights_l work_l active total)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  ((( &( "first" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def huffman_cost_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "first" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "first" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def huffman_cost_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "first" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def huffman_cost_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "x" ) )) # Int |-> ((Znth first work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((active - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (active - 1)) ”

noncomputable def huffman_cost_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "x" ) )) # Int |-> ((Znth first work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  ((( &( "second" ) )) # Int |->_)
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "x" ) )) # Int |-> ((Znth first work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def huffman_cost_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "second" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "x" ) )) # Int |-> ((Znth first work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def huffman_cost_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def huffman_cost_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((active - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (active - 1)) ”

noncomputable def huffman_cost_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> (active))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((( &( "merged" ) )) # Int |->_)
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((x + (Znth second work_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + (Znth second work_l (0 : Int)))) ”
) ∨
(
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((( &( "merged" ) )) # Int |->_)
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((x + (Znth second work_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + (Znth second work_l (0 : Int)))) ”
)

noncomputable def huffman_cost_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((( &( "merged" ) )) # Int |->_)
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((x + (Znth second work_l (0 : Int))) <= INT_MAX) ”

noncomputable def huffman_cost_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((( &( "merged" ) )) # Int |->_)
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((INT_MIN) <= (x + (Znth second work_l (0 : Int)))) ”

noncomputable def huffman_cost_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((( &( "merged" ) )) # Int |-> ((x + (Znth second work_l (0 : Int)))))
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((total + (x + (Znth second work_l (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + (x + (Znth second work_l (0 : Int))))) ”
) ∨
(
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((( &( "merged" ) )) # Int |-> ((x + (Znth second work_l (0 : Int)))))
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((total + (x + (Znth second work_l (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + (x + (Znth second work_l (0 : Int))))) ”
)

noncomputable def huffman_cost_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((( &( "merged" ) )) # Int |-> ((x + (Znth second work_l (0 : Int)))))
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((total + (x + (Znth second work_l (0 : Int)))) <= INT_MAX) ”

noncomputable def huffman_cost_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((( &( "merged" ) )) # Int |-> ((x + (Znth second work_l (0 : Int)))))
  ** (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((INT_MIN) <= (total + (x + (Znth second work_l (0 : Int))))) ”

noncomputable def huffman_cost_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))
  ** ((( &( "merged" ) )) # Int |-> ((x + (Znth second work_l (0 : Int)))))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> ((total + (x + (Znth second work_l (0 : Int))))))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (((active - 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((active - 1) + 1)) ”

noncomputable def huffman_cost_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))
  ** ((( &( "merged" ) )) # Int |-> ((x + (Znth second work_l (0 : Int)))))
  ** ((( &( "y" ) )) # Int |-> ((Znth second work_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "active" ) )) # Int |-> ((active - 1)))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "second" ) )) # Int |-> (second))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "total" ) )) # Int |-> ((total + (x + (Znth second work_l (0 : Int))))))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def huffman_cost_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Int) (weights_l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) ,
  (intArray.undef_full ( &( "work" ) ) 8)
  ** (intArray.full weights n weights_l)
|--
  EX copied : (List Int), EX remaining : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (weights_l = (copied ++ remaining)) ” &&
  “ (((@Zlength Int) (copied)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "work" ) ) (0 : Int) (0 : Int) copied)
  ** (intArray.undef_seg ( &( "work" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Int) (weights_l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) ,
  (intArray.undef_full ( &( "work" ) ) 8)
|--
  EX remaining : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (weights_l = ((@List.nil Int) ++ remaining)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (intArray.undef_seg ( &( "work" ) ) (0 : Int) n)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
)

noncomputable def huffman_cost_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  (intArray.seg ( &( "work" ) ) (0 : Int) (i + 1) (copied ++ ((Znth i weights_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "work" ) ) (i + 1) n)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX copied_2 : (List Int), EX remaining_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (weights_l = (copied_2 ++ remaining_2)) ” &&
  “ (((@Zlength Int) (copied_2)) = (i + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "work" ) ) (0 : Int) (i + 1) copied_2)
  ** (intArray.undef_seg ( &( "work" ) ) (i + 1) n)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  TT && emp 
|--
  EX remaining_2 : (List Int),
  “ ((copied ++ remaining) = ((copied ++ ((Znth ((@Zlength Int) (copied)) (copied ++ remaining) (0 : Int)) :: (@List.nil Int))) ++ remaining_2)) ” &&
  “ (((@Zlength Int) ((copied ++ ((Znth ((@Zlength Int) (copied)) (copied ++ remaining) (0 : Int)) :: (@List.nil Int))))) = (((@Zlength Int) (copied)) + 1)) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (copied)) + 1)) ” &&
  “ ((((@Zlength Int) (copied)) + 1) <= ((@Zlength Int) ((copied ++ remaining)))) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "work" ) ) (0 : Int) i copied)
  ** (intArray.undef_seg ( &( "work" ) ) i n)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX work_l : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (n) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (n) (work_l))) ” &&
  “ (HuffmanProgress weights_l work_l n (0 : Int)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  TT && emp 
|--
  “ (HuffmanProgress weights_l copied n (0 : Int)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (n) (copied))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (n) (copied))) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  (HuffmanProgress weights_l copied n (0 : Int))

noncomputable def huffman_cost_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (n) (copied)))

noncomputable def huffman_cost_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (n) (copied)))

noncomputable def huffman_cost_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX work_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= active) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1) ” &&
  “ ((0 : Int) < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ (HuffmanProgress weights_l work_l_2 active total) ” &&
  “ (HuffmanMinScan work_l_2 1 (0 : Int)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l_2)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  TT && emp 
|--
  “ (HuffmanMinScan work_l 1 (0 : Int)) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  (HuffmanMinScan work_l 1 (0 : Int))

noncomputable def huffman_cost_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i < active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i < active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < i) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanProgress weights_l work_l active total) ” &&
  “ (HuffmanMinScan work_l i first) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX work_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= active) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ (HuffmanProgress weights_l work_l_2 active total) ” &&
  “ (HuffmanMinScan work_l_2 (i + 1) i) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l_2)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  TT && emp 
|--
  “ (HuffmanMinScan work_l (i + 1) i) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  (HuffmanMinScan work_l (i + 1) i)

noncomputable def huffman_cost_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX work_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= active) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < (i + 1)) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ (HuffmanProgress weights_l work_l_2 active total) ” &&
  “ (HuffmanMinScan work_l_2 (i + 1) first) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l_2)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  TT && emp 
|--
  “ (HuffmanMinScan work_l (i + 1) first) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth first work_l (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < n)) (PreH4 : (i < active)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (work_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH11 : (2 <= active)) (PreH12 : (active <= n)) (PreH13 : (1 <= i)) (PreH14 : (i <= active)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first < i)) (PreH18 : (first < n)) (PreH19 : ((0 : Int) <= total)) (PreH20 : (total <= 56000)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : (HuffmanProgress weights_l work_l active total)) (PreH24 : (HuffmanMinScan work_l i first)) ,
  (HuffmanMinScan work_l (i + 1) first)

noncomputable def huffman_cost_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX work_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= (active - 1)) ” &&
  “ ((active - 1) < n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (active - 1)) ” &&
  “ (1 < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1) ” &&
  “ ((0 : Int) < n) ” &&
  “ (1 <= (Znth first work_l (0 : Int))) ” &&
  “ ((Znth first work_l (0 : Int)) <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) ((active - 1)) (work_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) ((active - 1)) (work_l_2))) ” &&
  “ (HuffmanFirstHeld weights_l work_l_2 (active - 1) (Znth first work_l (0 : Int)) total) ” &&
  “ (HuffmanMinScan work_l_2 1 (0 : Int)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l_2)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  TT && emp 
|--
  “ (HuffmanMinScan ((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)) 1 (0 : Int)) ” &&
  “ (HuffmanFirstHeld weights_l ((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)) (active - 1) (Znth first work_l (0 : Int)) total) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) ((active - 1)) (((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) ((active - 1)) (((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l))))) ” &&
  “ ((Znth first work_l (0 : Int)) <= 8000) ” &&
  “ (1 <= (Znth first work_l (0 : Int))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)))) = n) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (HuffmanMinScan ((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)) 1 (0 : Int))

noncomputable def huffman_cost_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (HuffmanFirstHeld weights_l ((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)) (active - 1) (Znth first work_l (0 : Int)) total)

noncomputable def huffman_cost_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) ((active - 1)) (((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))

noncomputable def huffman_cost_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) ((active - 1)) (((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))

noncomputable def huffman_cost_entail_wit_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  ((Znth first work_l (0 : Int)) <= 8000)

noncomputable def huffman_cost_entail_wit_7_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (1 <= (Znth first work_l (0 : Int)))

noncomputable def huffman_cost_entail_wit_7_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (((@Zlength Int) (((@replace_Znth Int) (first) ((Znth (active - 1) work_l (0 : Int))) (work_l)))) = n)

noncomputable def huffman_cost_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX work_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= active) ” &&
  “ (active < n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= active) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ (i < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ (HuffmanFirstHeld weights_l work_l_2 active x total) ” &&
  “ (HuffmanMinScan work_l_2 (i + 1) i) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l_2)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  TT && emp 
|--
  “ (HuffmanMinScan work_l (i + 1) i) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) < (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  (HuffmanMinScan work_l (i + 1) i)

noncomputable def huffman_cost_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX work_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= active) ” &&
  “ (active < n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= active) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= second) ” &&
  “ (second < (i + 1)) ” &&
  “ (second < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l_2))) ” &&
  “ (HuffmanFirstHeld weights_l work_l_2 active x total) ” &&
  “ (HuffmanMinScan work_l_2 (i + 1) second) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l_2)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  TT && emp 
|--
  “ (HuffmanMinScan work_l (i + 1) second) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : ((Znth i work_l (0 : Int)) >= (Znth second work_l (0 : Int)))) (PreH2 : (i < active)) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (work_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH9 : (1 <= active)) (PreH10 : (active < n)) (PreH11 : (1 <= i)) (PreH12 : (i <= active)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= first)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= second)) (PreH17 : (second < i)) (PreH18 : (second < n)) (PreH19 : (1 <= x)) (PreH20 : (x <= 8000)) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 56000)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH25 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH26 : (HuffmanMinScan work_l i second)) ,
  (HuffmanMinScan work_l (i + 1) second)

noncomputable def huffman_cost_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  EX work_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l_2)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= ((active - 1) + 1)) ” &&
  “ (((active - 1) + 1) <= n) ” &&
  “ ((0 : Int) <= (total + (x + (Znth second work_l (0 : Int))))) ” &&
  “ ((total + (x + (Znth second work_l (0 : Int)))) <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (((active - 1) + 1)) (work_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (((active - 1) + 1)) (work_l_2))) ” &&
  “ (HuffmanProgress weights_l work_l_2 ((active - 1) + 1) (total + (x + (Znth second work_l (0 : Int))))) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l_2)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  TT && emp 
|--
  “ (HuffmanProgress weights_l ((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))) ((active - 1) + 1) (total + (x + (Znth second work_l (0 : Int))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (((active - 1) + 1)) (((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l))))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (((active - 1) + 1)) (((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l))))))) ” &&
  “ ((total + (x + (Znth second work_l (0 : Int)))) <= 56000) ” &&
  “ ((0 : Int) <= (total + (x + (Znth second work_l (0 : Int))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))) = n) ”
  &&  emp
)

noncomputable def huffman_cost_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (HuffmanProgress weights_l ((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))) ((active - 1) + 1) (total + (x + (Znth second work_l (0 : Int)))))

noncomputable def huffman_cost_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (((active - 1) + 1)) (((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))))

noncomputable def huffman_cost_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (((active - 1) + 1)) (((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))))

noncomputable def huffman_cost_entail_wit_9_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((total + (x + (Znth second work_l (0 : Int)))) <= 56000)

noncomputable def huffman_cost_entail_wit_9_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  ((0 : Int) <= (total + (x + (Znth second work_l (0 : Int)))))

noncomputable def huffman_cost_entail_wit_9_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((active - 1)) ((x + (Znth second work_l (0 : Int)))) (((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))))) = n)

noncomputable def huffman_cost_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (active = 1) ” &&
  “ (HuffmanOptimalCost weights_l total) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.undef_full ( &( "work" ) ) 8)
) ∨
(
forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (HuffmanOptimalCost weights_l total) ”
  &&  (intArray.undef_full ( &( "work" ) ) 8)
)

noncomputable def huffman_cost_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (HuffmanOptimalCost weights_l total) ”

noncomputable def huffman_cost_entail_wit_10_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (n : Int) (work_l : (List Int)) (active : Int) (total : Int) ,
forall (PreH1 : (active <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active <= n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= 56000)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH14 : (HuffmanProgress weights_l work_l active total)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  (intArray.undef_full ( &( "work" ) ) 8)

noncomputable def huffman_cost_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (active : Int) (total : Int) ,
forall (PreH1 : (active = 1)) (PreH2 : (HuffmanOptimalCost weights_l total)) ,
  (intArray.full weights n weights_l)
|--
  “ (HuffmanOptimalCost weights_l total) ”
  &&  (intArray.full weights n weights_l)

noncomputable def huffman_cost_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "work" ) ) (0 : Int) i copied)
  ** (intArray.undef_seg ( &( "work" ) ) i n)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (weights_l = (copied ++ remaining)) ” &&
  “ (((@Zlength Int) (copied)) = i) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((weights + (i * sizeof(INT)))) # Int |-> ((Znth i weights_l (0 : Int))))
  ** (intArray.missing_i weights i (0 : Int) n weights_l)
  ** (intArray.seg ( &( "work" ) ) (0 : Int) i copied)
  ** (intArray.undef_seg ( &( "work" ) ) i n)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (copied : (List Int)) (remaining : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH7 : (weights_l = (copied ++ remaining))) (PreH8 : (((@Zlength Int) (copied)) = i)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) ,
  (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "work" ) ) (0 : Int) i copied)
  ** (intArray.undef_seg ( &( "work" ) ) i n)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (weights_l = (copied ++ remaining)) ” &&
  “ (((@Zlength Int) (copied)) = i) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((( &( "work" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "work" ) ) (i + 1) n)
  ** (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "work" ) ) (0 : Int) i copied)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (i < active)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (work_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH10 : (2 <= active)) (PreH11 : (active <= n)) (PreH12 : (1 <= i)) (PreH13 : (i <= active)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= first)) (PreH16 : (first < i)) (PreH17 : (first < n)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= 56000)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : (HuffmanProgress weights_l work_l active total)) (PreH23 : (HuffmanMinScan work_l i first)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i < active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < i) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanProgress weights_l work_l active total) ” &&
  “ (HuffmanMinScan work_l i first) ”
  &&  (((( &( "work" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i work_l (0 : Int))))
  ** (intArray.missing_i ( &( "work" ) ) i (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (i < active)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (work_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH10 : (2 <= active)) (PreH11 : (active <= n)) (PreH12 : (1 <= i)) (PreH13 : (i <= active)) (PreH14 : (i <= n)) (PreH15 : ((0 : Int) <= first)) (PreH16 : (first < i)) (PreH17 : (first < n)) (PreH18 : ((0 : Int) <= total)) (PreH19 : (total <= 56000)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH22 : (HuffmanProgress weights_l work_l active total)) (PreH23 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i < active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < i) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanProgress weights_l work_l active total) ” &&
  “ (HuffmanMinScan work_l i first) ”
  &&  (((( &( "work" ) ) + (first * sizeof(INT)))) # Int |-> ((Znth first work_l (0 : Int))))
  ** (intArray.missing_i ( &( "work" ) ) first (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i >= active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < i) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanProgress weights_l work_l active total) ” &&
  “ (HuffmanMinScan work_l i first) ”
  &&  (((( &( "work" ) ) + (first * sizeof(INT)))) # Int |-> ((Znth first work_l (0 : Int))))
  ** (intArray.missing_i ( &( "work" ) ) first (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i >= active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < i) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanProgress weights_l work_l active total) ” &&
  “ (HuffmanMinScan work_l i first) ”
  &&  (((( &( "work" ) ) + ((active - 1) * sizeof(INT)))) # Int |-> ((Znth (active - 1) work_l (0 : Int))))
  ** (intArray.missing_i ( &( "work" ) ) (active - 1) (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (2 <= active)) (PreH9 : (active <= n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < i)) (PreH15 : (first < n)) (PreH16 : ((0 : Int) <= total)) (PreH17 : (total <= 56000)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH20 : (HuffmanProgress weights_l work_l active total)) (PreH21 : (HuffmanMinScan work_l i first)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i >= active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (2 <= active) ” &&
  “ (active <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < i) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanProgress weights_l work_l active total) ” &&
  “ (HuffmanMinScan work_l i first) ”
  &&  (((( &( "work" ) ) + (first * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "work" ) ) first (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i < active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i < active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= active) ” &&
  “ (active < n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= second) ” &&
  “ (second < i) ” &&
  “ (second < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanFirstHeld weights_l work_l active x total) ” &&
  “ (HuffmanMinScan work_l i second) ”
  &&  (((( &( "work" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i work_l (0 : Int))))
  ** (intArray.missing_i ( &( "work" ) ) i (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i < active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i < active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= active) ” &&
  “ (active < n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= second) ” &&
  “ (second < i) ” &&
  “ (second < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanFirstHeld weights_l work_l active x total) ” &&
  “ (HuffmanMinScan work_l i second) ”
  &&  (((( &( "work" ) ) + (second * sizeof(INT)))) # Int |-> ((Znth second work_l (0 : Int))))
  ** (intArray.missing_i ( &( "work" ) ) second (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i >= active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= active) ” &&
  “ (active < n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= second) ” &&
  “ (second < i) ” &&
  “ (second < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanFirstHeld weights_l work_l active x total) ” &&
  “ (HuffmanMinScan work_l i second) ”
  &&  (((( &( "work" ) ) + (second * sizeof(INT)))) # Int |-> ((Znth second work_l (0 : Int))))
  ** (intArray.missing_i ( &( "work" ) ) second (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i >= active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= active) ” &&
  “ (active < n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= second) ” &&
  “ (second < i) ” &&
  “ (second < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanFirstHeld weights_l work_l active x total) ” &&
  “ (HuffmanMinScan work_l i second) ”
  &&  (((( &( "work" ) ) + ((active - 1) * sizeof(INT)))) # Int |-> ((Znth (active - 1) work_l (0 : Int))))
  ** (intArray.missing_i ( &( "work" ) ) (active - 1) (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i >= active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= active) ” &&
  “ (active < n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= second) ” &&
  “ (second < i) ” &&
  “ (second < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanFirstHeld weights_l work_l active x total) ” &&
  “ (HuffmanMinScan work_l i second) ”
  &&  (((( &( "work" ) ) + (second * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "work" ) ) second (0 : Int) n work_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)

noncomputable def huffman_cost_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (weights : Int) (n : Int) (work_l : (List Int)) (active : Int) (i : Int) (first : Int) (second : Int) (x : Int) (total : Int) ,
forall (PreH1 : (i >= active)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (((@Zlength Int) (weights_l)) = n)) (PreH5 : (((@Zlength Int) (work_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l)) (PreH8 : (1 <= active)) (PreH9 : (active < n)) (PreH10 : (1 <= i)) (PreH11 : (i <= active)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < n)) (PreH15 : ((0 : Int) <= second)) (PreH16 : (second < i)) (PreH17 : (second < n)) (PreH18 : (1 <= x)) (PreH19 : (x <= 8000)) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 56000)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l)))) (PreH24 : (HuffmanFirstHeld weights_l work_l active x total)) (PreH25 : (HuffmanMinScan work_l i second)) ,
  (intArray.full ( &( "work" ) ) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)
|--
  “ (i >= active) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (work_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) weights_l) ” &&
  “ (1 <= active) ” &&
  “ (active < n) ” &&
  “ (1 <= i) ” &&
  “ (i <= active) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < n) ” &&
  “ ((0 : Int) <= second) ” &&
  “ (second < i) ” &&
  “ (second < n) ” &&
  “ (1 <= x) ” &&
  “ (x <= 8000) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 56000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (8000)) ((@sublist Int) ((0 : Int)) (active) (work_l))) ” &&
  “ (HuffmanFirstHeld weights_l work_l active x total) ” &&
  “ (HuffmanMinScan work_l i second) ”
  &&  (((( &( "work" ) ) + ((active - 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "work" ) ) (active - 1) (0 : Int) n ((@replace_Znth Int) (second) ((Znth (active - 1) work_l (0 : Int))) (work_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "work" ) ) n 8)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_huffman_cost_safety_wit_1 : huffman_cost_safety_wit_1 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_2 : huffman_cost_safety_wit_2 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_3 : huffman_cost_safety_wit_3 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_4 : huffman_cost_safety_wit_4 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_5 : huffman_cost_safety_wit_5 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_6 : huffman_cost_safety_wit_6 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_7 : huffman_cost_safety_wit_7 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_8 : huffman_cost_safety_wit_8 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_9 : huffman_cost_safety_wit_9 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_10 : huffman_cost_safety_wit_10 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_11 : huffman_cost_safety_wit_11 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_12 : huffman_cost_safety_wit_12 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_13 : huffman_cost_safety_wit_13 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_14 : huffman_cost_safety_wit_14 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_15 : huffman_cost_safety_wit_15 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_16 : huffman_cost_safety_wit_16 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_17 : huffman_cost_safety_wit_17 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_18 : huffman_cost_safety_wit_18 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_19 : huffman_cost_safety_wit_19 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_20 : huffman_cost_safety_wit_20 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_21 : huffman_cost_safety_wit_21 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_24 : huffman_cost_safety_wit_24 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_25 : huffman_cost_safety_wit_25 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_5 : huffman_cost_entail_wit_5 (programVariables := programVariables)
  proof_of_huffman_cost_return_wit_1 : huffman_cost_return_wit_1 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_1 : huffman_cost_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_2 : huffman_cost_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_3 : huffman_cost_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_4 : huffman_cost_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_5 : huffman_cost_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_6 : huffman_cost_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_7 : huffman_cost_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_8 : huffman_cost_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_9 : huffman_cost_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_10 : huffman_cost_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_11 : huffman_cost_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_12 : huffman_cost_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_huffman_cost_partial_solve_wit_13 : huffman_cost_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_22 : huffman_cost_safety_wit_22 (programVariables := programVariables)
  proof_of_huffman_cost_safety_wit_23 : huffman_cost_safety_wit_23 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_1 : huffman_cost_entail_wit_1 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_2 : huffman_cost_entail_wit_2 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_3 : huffman_cost_entail_wit_3 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_4 : huffman_cost_entail_wit_4 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_6_1 : huffman_cost_entail_wit_6_1 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_6_2 : huffman_cost_entail_wit_6_2 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_7 : huffman_cost_entail_wit_7 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_8_1 : huffman_cost_entail_wit_8_1 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_8_2 : huffman_cost_entail_wit_8_2 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_9 : huffman_cost_entail_wit_9 (programVariables := programVariables)
  proof_of_huffman_cost_entail_wit_10 : huffman_cost_entail_wit_10 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_goal
