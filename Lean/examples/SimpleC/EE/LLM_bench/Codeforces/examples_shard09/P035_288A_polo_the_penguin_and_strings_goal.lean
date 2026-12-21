import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P035_288A_polo_the_penguin_and_strings_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k <= n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (k <= n)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000)) (PreH5 : (1 <= alphabet_size)) (PreH6 : (alphabet_size <= 26)) (PreH7 : (n = length)) (PreH8 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (n <= 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (k <= n)) (PreH3 : (1 <= length)) (PreH4 : (length <= 1000000)) (PreH5 : (1 <= alphabet_size)) (PreH6 : (alphabet_size <= 26)) (PreH7 : (n = length)) (PreH8 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ False ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (k ≠ 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ False ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (97))
  ** (charArray.undef_seg out 1 (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (97))
  ** (charArray.undef_seg out 1 (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (k ≠ 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ((( &( "alt" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ ((n - (k - 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - (k - 2))) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (k ≠ 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ((( &( "alt" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ ((k - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - 2)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (k ≠ 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ((( &( "alt" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (k ≠ 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "alt" ) )) # Int |-> ((n - (k - 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  (charArray.full out (i + 1) ((AlternatingPrefix (i)) ++ ((signed_last_nbits ((97 + (Z.rem i 2))) (8)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (i + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  (charArray.full out (i + 1) ((AlternatingPrefix (i)) ++ ((signed_last_nbits ((97 + (Z.rem i 2))) (8)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (i + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ ((97 + (Z.rem i 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (97 + (Z.rem i 2))) ”
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ ((97 + (Z.rem i 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (97 + (Z.rem i 2))) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ ((97 + (Z.rem i 2)) <= INT_MAX) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ ((INT_MIN) <= (97 + (Z.rem i 2))) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ ((i ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2)))) (PreH9 : (2 <= alt)) (PreH10 : (alt <= n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (k - 2))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))
  ** (charArray.undef_seg out (alt + i) (n + 1))
|--
  “ ((k - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - 2)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2)))) (PreH9 : (2 <= alt)) (PreH10 : (alt <= n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (k - 2))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))
  ** (charArray.undef_seg out (alt + i) (n + 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((99 + i) :: (@List.nil Int))))
  ** (charArray.undef_seg out ((alt + i) + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((99 + i) :: (@List.nil Int))))
  ** (charArray.undef_seg out ((alt + i) + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))
  ** (charArray.undef_seg out (alt + i) (n + 1))
|--
  “ ((alt + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (alt + i)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))
  ** (charArray.undef_seg out (alt + i) (n + 1))
|--
  “ ((99 + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (99 + i)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))
  ** (charArray.undef_seg out (alt + i) (n + 1))
|--
  “ (99 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 99) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))
  ** (charArray.undef_seg out (alt + i) (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) ,
forall (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2)))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "alt" ) )) # Int |-> (alt))
  ** (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  (((out + (1 * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (97))
|--
  “ (n = 1) ” &&
  “ (k = 1) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k))))) ”
  &&  (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  (((out + (1 * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (97))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length 1 ((@Option.some (List Int)) ((PoloCandidate (length) (1))))) ”
  &&  (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  (((out + (1 * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (97))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length 1 ((@Option.some (List Int)) ((PoloCandidate (length) (1))))) ”

noncomputable def solver_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  (((out + (1 * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (97))
|--
  (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (k ≠ 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  (charArray.undef_full out (n + 1))
|--
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 26) ” &&
  “ (k <= n) ” &&
  “ ((n - (k - 2)) = (n - (k - 2))) ” &&
  “ (2 <= (n - (k - 2))) ” &&
  “ ((n - (k - 2)) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - (k - 2))) ”
  &&  (charArray.full out (0 : Int) (AlternatingPrefix ((0 : Int))))
  ** (charArray.undef_seg out (0 : Int) (n + 1))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (k ≠ 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  TT && emp 
|--
  “ ((AlternatingPrefix ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k ≠ 1)) (PreH2 : (k ≠ 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ((AlternatingPrefix ((0 : Int))) = (@List.nil Int))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  (charArray.full out (i + 1) ((AlternatingPrefix (i)) ++ ((signed_last_nbits ((97 + (Z.rem i 2))) (8)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (i + 1) (n + 1))
|--
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 26) ” &&
  “ (k <= n) ” &&
  “ (alt = (n - (k - 2))) ” &&
  “ (2 <= alt) ” &&
  “ (alt <= n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= alt) ”
  &&  (charArray.full out (i + 1) (AlternatingPrefix ((i + 1))))
  ** (charArray.undef_seg out (i + 1) (n + 1))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  TT && emp 
|--
  “ (((AlternatingPrefix (i)) ++ ((signed_last_nbits ((97 + (Z.rem i 2))) (8)) :: (@List.nil Int))) = (AlternatingPrefix ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  (((AlternatingPrefix (i)) ++ ((signed_last_nbits ((97 + (Z.rem i 2))) (8)) :: (@List.nil Int))) = (AlternatingPrefix ((i + 1))))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 26) ” &&
  “ (k <= n) ” &&
  “ (alt = (n - (k - 2))) ” &&
  “ (2 <= alt) ” &&
  “ (alt <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (k - 2)) ”
  &&  (charArray.full out (alt + (0 : Int)) ((AlternatingPrefix (alt)) ++ (IncreasingTail ((0 : Int)))))
  ** (charArray.undef_seg out (alt + (0 : Int)) (n + 1))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  (charArray.full out i (AlternatingPrefix (i)))
|--
  (charArray.full out (alt + (0 : Int)) ((AlternatingPrefix (alt)) ++ (IncreasingTail ((0 : Int)))))
)

noncomputable def solver_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  (charArray.full out i (AlternatingPrefix (i)))
|--
  (charArray.full out (alt + (0 : Int)) ((AlternatingPrefix (alt)) ++ (IncreasingTail ((0 : Int)))))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((99 + i) :: (@List.nil Int))))
  ** (charArray.undef_seg out ((alt + i) + 1) (n + 1))
|--
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 26) ” &&
  “ (k <= n) ” &&
  “ (alt = (n - (k - 2))) ” &&
  “ (2 <= alt) ” &&
  “ (alt <= n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (k - 2)) ”
  &&  (charArray.full out (alt + (i + 1)) ((AlternatingPrefix (alt)) ++ (IncreasingTail ((i + 1)))))
  ** (charArray.undef_seg out (alt + (i + 1)) (n + 1))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((99 + i) :: (@List.nil Int))))
|--
  (charArray.full out (alt + (i + 1)) ((AlternatingPrefix (alt)) ++ (IncreasingTail ((i + 1)))))
)

noncomputable def solver_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((99 + i) :: (@List.nil Int))))
|--
  (charArray.full out (alt + (i + 1)) ((AlternatingPrefix (alt)) ++ (IncreasingTail ((i + 1)))))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out ((alt + i) + 1) (n + 1))
|--
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 26) ” &&
  “ (k <= n) ” &&
  “ (alt = (n - (k - 2))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k))))) ”
  &&  (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size ((@Option.some (List Int)) ((PoloCandidate (length) (alphabet_size))))) ”
  &&  (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size ((@Option.some (List Int)) ((PoloCandidate (length) (alphabet_size))))) ”

noncomputable def solver_entail_wit_6_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out ((alt + i) + 1) (((AlternatingPrefix (alt)) ++ (IncreasingTail (i))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) ,
forall (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2)))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX out_spec : (Option (List Int)), EX xs : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size out_spec) ” &&
  “ (P035ReturnBridge out_spec 1) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (out_spec = ((@Option.some (List Int)) (xs))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (xs)) = n) ”
  &&  (charArray.full out (n + 1) (xs ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (alt : Int) ,
forall (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2)))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((PoloCandidate (length) (alphabet_size)))) = length) ” &&
  “ (P035ReturnBridge ((@Option.some (List Int)) ((PoloCandidate (length) (alphabet_size)))) 1) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (alt : Int) ,
forall (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2)))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  (((@Zlength Int) ((PoloCandidate (length) (alphabet_size)))) = length)

noncomputable def solver_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (alt : Int) ,
forall (PreH1 : (n = length)) (PreH2 : (k = alphabet_size)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 26)) (PreH7 : (k <= n)) (PreH8 : (alt = (n - (k - 2)))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  (P035ReturnBridge ((@Option.some (List Int)) ((PoloCandidate (length) (alphabet_size)))) 1)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  (charArray.full out (n + 1) ((PoloCandidate (n) (k)) ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX out_spec : (Option (List Int)), EX xs : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size out_spec) ” &&
  “ (P035ReturnBridge out_spec 1) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (out_spec = ((@Option.some (List Int)) (xs))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (xs)) = n) ”
  &&  (charArray.full out (n + 1) (xs ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((PoloCandidate (1) (1)))) = 1) ” &&
  “ (P035ReturnBridge ((@Option.some (List Int)) ((PoloCandidate (1) (1)))) 1) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size ((@Option.some (List Int)) ((PoloCandidate (1) (1))))) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  (((@Zlength Int) ((PoloCandidate (1) (1)))) = 1)

noncomputable def solver_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  (P035ReturnBridge ((@Option.some (List Int)) ((PoloCandidate (1) (1)))) 1)

noncomputable def solver_return_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = 1)) (PreH2 : (k = 1)) (PreH3 : (n = length)) (PreH4 : (k = alphabet_size)) (PreH5 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  n k ((@Option.some (List Int)) ((PoloCandidate (n) (k)))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size ((@Option.some (List Int)) ((PoloCandidate (1) (1)))))

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)) ,
  (charArray.undef_full out (n + 1))
|--
  EX out_spec : (Option (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size out_spec) ” &&
  “ (P035ReturnBridge out_spec (0 : Int)) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (out_spec = (@Option.none (List Int))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.undef_full out (n + 1))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)) ,
  TT && emp 
|--
  “ (P035ReturnBridge (@Option.none (List Int)) (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size (@Option.none (List Int))) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)) ,
  (P035ReturnBridge (@Option.none (List Int)) (0 : Int))

noncomputable def solver_return_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (k > n)) (PreH2 : (1 <= length)) (PreH3 : (length <= 1000000)) (PreH4 : (1 <= alphabet_size)) (PreH5 : (alphabet_size <= 26)) (PreH6 : (n = length)) (PreH7 : (k = alphabet_size)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size (@Option.none (List Int)))

noncomputable def solver_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  (charArray.undef_full out (n + 1))
|--
  EX out_spec : (Option (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size out_spec) ” &&
  “ (P035ReturnBridge out_spec (0 : Int)) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (out_spec = (@Option.none (List Int))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.undef_full out (n + 1))
) ∨
(
forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  TT && emp 
|--
  “ (P035ReturnBridge (@Option.none (List Int)) (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size (@Option.none (List Int))) ”
  &&  emp
)

noncomputable def solver_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  (P035ReturnBridge (@Option.none (List Int)) (0 : Int))

noncomputable def solver_return_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : (k = 1)) (PreH3 : (k <= n)) (PreH4 : (1 <= length)) (PreH5 : (length <= 1000000)) (PreH6 : (1 <= alphabet_size)) (PreH7 : (alphabet_size <= 26)) (PreH8 : (n = length)) (PreH9 : (k = alphabet_size)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.Spec  length alphabet_size (@Option.none (List Int)))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  (charArray.undef_full out (n + 1))
|--
  “ (k = 1) ” &&
  “ (n <= 1) ” &&
  “ (k = 1) ” &&
  “ (k <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000) ” &&
  “ (1 <= alphabet_size) ” &&
  “ (alphabet_size <= 26) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ”
  &&  (((out + ((0 : Int) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out 1 (n + 1))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (n <= 1)) (PreH3 : (k = 1)) (PreH4 : (k <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000)) (PreH7 : (1 <= alphabet_size)) (PreH8 : (alphabet_size <= 26)) (PreH9 : (n = length)) (PreH10 : (k = alphabet_size)) ,
  (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (97))
  ** (charArray.undef_seg out 1 (n + 1))
|--
  “ (k = 1) ” &&
  “ (n <= 1) ” &&
  “ (k = 1) ” &&
  “ (k <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000) ” &&
  “ (1 <= alphabet_size) ” &&
  “ (alphabet_size <= 26) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ”
  &&  (((out + (1 * sizeof(CHAR)))) # Char |->_)
  ** (((out + ((0 : Int) * sizeof(CHAR)))) # Char |-> (97))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < alt)) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= alt)) ,
  (charArray.full out i (AlternatingPrefix (i)))
  ** (charArray.undef_seg out i (n + 1))
|--
  “ (i < alt) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 26) ” &&
  “ (k <= n) ” &&
  “ (alt = (n - (k - 2))) ” &&
  “ (2 <= alt) ” &&
  “ (alt <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= alt) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (i + 1) (n + 1))
  ** (charArray.full out i (AlternatingPrefix (i)))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i < (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))
  ** (charArray.undef_seg out (alt + i) (n + 1))
|--
  “ (i < (k - 2)) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 26) ” &&
  “ (k <= n) ” &&
  “ (alt = (n - (k - 2))) ” &&
  “ (2 <= alt) ” &&
  “ (alt <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (k - 2)) ”
  &&  (((out + ((alt + i) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((alt + i) + 1) (n + 1))
  ** (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (length : Int) (alphabet_size : Int) (n : Int) (k : Int) (out : Int) (alt : Int) (i : Int) ,
forall (PreH1 : (i >= (k - 2))) (PreH2 : (n = length)) (PreH3 : (k = alphabet_size)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 26)) (PreH8 : (k <= n)) (PreH9 : (alt = (n - (k - 2)))) (PreH10 : (2 <= alt)) (PreH11 : (alt <= n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (k - 2))) ,
  (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))
  ** (charArray.undef_seg out (alt + i) (n + 1))
|--
  “ (i >= (k - 2)) ” &&
  “ (n = length) ” &&
  “ (k = alphabet_size) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 26) ” &&
  “ (k <= n) ” &&
  “ (alt = (n - (k - 2))) ” &&
  “ (2 <= alt) ” &&
  “ (alt <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (k - 2)) ”
  &&  (((out + (n * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i out n (alt + i) (n + 1))
  ** (charArray.full out (alt + i) ((AlternatingPrefix (alt)) ++ (IncreasingTail (i))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_4 : solver_return_wit_4 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_goal
