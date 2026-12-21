import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program
import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program
open SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P1026_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.max_words.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL input_n : Int,
ALL input_k : Int,
ALL input_s : Int,
ALL input_text : Int,
ALL input_words : Int,
ALL input_lengths : Int,
ALL input_ending : Int,
ALL input_cnt : Int,
ALL input_dp : Int,
ALL text_l : (List Int),
ALL words_l : (List Int),
ALL lengths_l : (List Int),
ALL initial_ending_cells : (List (Option Int)),
ALL initial_cnt_cells : (List (Option Int)),
ALL initial_dp_cells : (List (Option Int)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((n, (k, (s, (text, (words, (lengths, (ending, (cnt, dp)))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (n = input_n) ” &&
  “ (k = input_k) ” &&
  “ (s = input_s) ” &&
  “ (text = input_text) ” &&
  “ (words = input_words) ” &&
  “ (lengths = input_lengths) ” &&
  “ (ending = input_ending) ” &&
  “ (cnt = input_cnt) ” &&
  “ (dp = input_dp) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (text_l)) = input_n) ” &&
  “ (((@Zlength Int) (lengths_l)) = input_s) ” &&
  “ (((@Zlength Int) (words_l)) = (201 * input_s)) ” &&
  “ forall (character_index : Int), ((((0 : Int) <= character_index) ∧ (character_index < input_n)) -> (((0 : Int) <= ((@Znth Int) (character_index) (text_l) ((0 : Int)))) ∧ (((@Znth Int) (character_index) (text_l) ((0 : Int))) <= 25))) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> (((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)) ∧ forall (character_index : Int), (((((0 : Int) <= character_index) ∧ (character_index < ((@Znth Int) (word_index) (lengths_l) ((0 : Int))))) ∧ (character_index < 200)) -> (((0 : Int) <= ((@Znth Int) (((word_index * 201) + character_index)) (words_l) ((0 : Int)))) ∧ (((@Znth Int) (((word_index * 201) + character_index)) (words_l) ((0 : Int))) <= 25))))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_ending_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_dp_cells) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 initial_ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) initial_cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) initial_dp_cells)))
(fun ((n, (k, (s, (text, (words, (lengths, (ending, (cnt, dp)))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (EX ending_cells : (List (Option Int)), EX ending_values : (List Int), EX cnt_cells : (List (Option Int)), EX cnt_values : (List Int), EX dp_cells : (List (Option Int)), EX dp_values : (List Int),
  “ (MaximumWordCount input_n input_k input_s text_l words_l lengths_l retval) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (TableCells cnt_cells cnt_values) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (DPCells dp_cells dp_values (input_n + 1) (input_k + 1)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells))) F)

noncomputable def FnPtrSpec.max_words.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "max_words" ) ) (Specs.max_words.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program_spec
