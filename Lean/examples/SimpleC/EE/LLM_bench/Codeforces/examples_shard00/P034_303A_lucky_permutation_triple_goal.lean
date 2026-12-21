import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P034_303A_lucky_permutation_triple_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out (3 * n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out (3 * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out (3 * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) ,
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out (3 * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (intArray.seg out (0 : Int) (i + 1) (a ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) (3 * n))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (intArray.seg out (0 : Int) (i + 1) (a ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) (3 * n))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg out (0 : Int) i a)
  ** (intArray.undef_seg out i (3 * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (intArray.seg out n ((n + i) + 1) (b ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg out ((n + i) + 1) (3 * n))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (intArray.seg out n ((n + i) + 1) (b ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg out ((n + i) + 1) (3 * n))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (n + i) b)
  ** (intArray.undef_seg out (n + i) (3 * n))
|--
  “ ((n + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + i)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (n + i) b)
  ** (intArray.undef_seg out (n + i) (3 * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (intArray.seg out (2 * n) (((2 * n) + i) + 1) (c ++ ((Z.rem (2 * i) n) :: (@List.nil Int))))
  ** (intArray.undef_seg out (((2 * n) + i) + 1) (3 * n))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (intArray.seg out (2 * n) (((2 * n) + i) + 1) (c ++ ((Z.rem (2 * i) n) :: (@List.nil Int))))
  ** (intArray.undef_seg out (((2 * n) + i) + 1) (3 * n))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  “ (((2 * n) + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * n) + i)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  “ (((2 * i) ≠ (INT_MIN)) ∨ (n ≠ (-1))) ” &&
  “ (n ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) ,
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_full out (3 * n))
|--
  EX a : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange (0 : Int) a) ”
  &&  (intArray.seg out (0 : Int) (0 : Int) a)
  ** (intArray.undef_seg out (0 : Int) (3 * n))
) ∨
(
forall (n : Int) ,
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  TT && emp 
|--
  “ (IdentityRange (0 : Int) (@List.nil Int)) ” &&
  “ ((Z.rem n 2) = 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (IdentityRange (0 : Int) (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ((Z.rem n 2) = 1)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (intArray.seg out (0 : Int) (i + 1) (a ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) (3 * n))
|--
  EX a_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange (i + 1) a_2) ”
  &&  (intArray.seg out (0 : Int) (i + 1) a_2)
  ** (intArray.undef_seg out (i + 1) (3 * n))
) ∨
(
forall (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  TT && emp 
|--
  “ (IdentityRange (i + 1) (a ++ (i :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (IdentityRange (i + 1) (a ++ (i :: (@List.nil Int))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (intArray.seg out (0 : Int) i a)
  ** (intArray.undef_seg out i (3 * n))
|--
  EX a_2 : (List Int), EX b : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange (0 : Int) b) ”
  &&  (intArray.seg out (0 : Int) n a_2)
  ** (intArray.seg out n (n + (0 : Int)) b)
  ** (intArray.undef_seg out (n + (0 : Int)) (3 * n))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (intArray.seg out (0 : Int) i a)
|--
  EX a_2 : (List Int), EX b : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange (0 : Int) b) ”
  &&  (intArray.seg out (0 : Int) n a_2)
  ** (intArray.seg out n (n + (0 : Int)) b)
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (intArray.seg out n ((n + i) + 1) (b ++ (i :: (@List.nil Int))))
  ** (intArray.undef_seg out ((n + i) + 1) (3 * n))
  ** (intArray.seg out (0 : Int) n a)
|--
  EX a_2 : (List Int), EX b_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange (i + 1) b_2) ”
  &&  (intArray.seg out (0 : Int) n a_2)
  ** (intArray.seg out n (n + (i + 1)) b_2)
  ** (intArray.undef_seg out (n + (i + 1)) (3 * n))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (intArray.seg out n ((n + i) + 1) (b ++ (i :: (@List.nil Int))))
|--
  EX b_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange n a) ” &&
  “ (IdentityRange (i + 1) b_2) ”
  &&  (intArray.seg out n (n + (i + 1)) b_2)
)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (n + i) b)
  ** (intArray.undef_seg out (n + i) (3 * n))
|--
  EX a_2 : (List Int), EX b_2 : (List Int), EX c : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange n b_2) ” &&
  “ (TwiceModRange n (0 : Int) c) ”
  &&  (intArray.seg out (0 : Int) n a_2)
  ** (intArray.seg out n (2 * n) b_2)
  ** (intArray.seg out (2 * n) ((2 * n) + (0 : Int)) c)
  ** (intArray.undef_seg out ((2 * n) + (0 : Int)) (3 * n))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (intArray.seg out n (n + i) b)
|--
  EX b_2 : (List Int), EX c : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange n a) ” &&
  “ (IdentityRange n b_2) ” &&
  “ (TwiceModRange n (0 : Int) c) ”
  &&  (intArray.seg out n (2 * n) b_2)
  ** (intArray.seg out (2 * n) ((2 * n) + (0 : Int)) c)
)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (intArray.seg out (2 * n) (((2 * n) + i) + 1) (c ++ ((Z.rem (2 * i) n) :: (@List.nil Int))))
  ** (intArray.undef_seg out (((2 * n) + i) + 1) (3 * n))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
|--
  EX a_2 : (List Int), EX b_2 : (List Int), EX c_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange n b_2) ” &&
  “ (TwiceModRange n (i + 1) c_2) ”
  &&  (intArray.seg out (0 : Int) n a_2)
  ** (intArray.seg out n (2 * n) b_2)
  ** (intArray.seg out (2 * n) ((2 * n) + (i + 1)) c_2)
  ** (intArray.undef_seg out ((2 * n) + (i + 1)) (3 * n))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (intArray.seg out (2 * n) (((2 * n) + i) + 1) (c ++ ((Z.rem (2 * i) n) :: (@List.nil Int))))
|--
  EX c_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange n a) ” &&
  “ (IdentityRange n b) ” &&
  “ (TwiceModRange n (i + 1) c_2) ”
  &&  (intArray.seg out (2 * n) ((2 * n) + (i + 1)) c_2)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  EX a_2 : (List Int), EX b_2 : (List Int), EX c_2 : (List Int),
  “ (1 = 1) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib.Spec  n ((@Option.some (((List Int) × (List Int)) × (List Int))) (((@Prod.mk ((List Int) × (List Int)) (List Int)) (((@Prod.mk (List Int) (List Int)) (a_2) (b_2))) (c_2))))) ”
  &&  (intArray.full out (3 * n) (a_2 ++ (b_2 ++ c_2)))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
|--
  EX a_2 : (List Int), EX b_2 : (List Int), EX c_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib.Spec  n ((@Option.some (((List Int) × (List Int)) × (List Int))) (((@Prod.mk ((List Int) × (List Int)) (List Int)) (((@Prod.mk (List Int) (List Int)) (a_2) (b_2))) (c_2))))) ”
  &&  (intArray.full out (3 * n) (a_2 ++ (b_2 ++ c_2)))
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (out : Int) ,
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_full out (3 * n))
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib.Spec  n (@Option.none (((List Int) × (List Int)) × (List Int)))) ”
  &&  (intArray.undef_full out (3 * n))
) ∨
(
forall (n : Int) ,
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib.Spec  n (@Option.none (((List Int) × (List Int)) × (List Int)))) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib.Spec  n (@Option.none (((List Int) × (List Int)) × (List Int))))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (intArray.seg out (0 : Int) i a)
  ** (intArray.undef_seg out i (3 * n))
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (IdentityRange i a) ”
  &&  (((out + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (i + 1) (3 * n))
  ** (intArray.seg out (0 : Int) i a)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (n + i) b)
  ** (intArray.undef_seg out (n + i) (3 * n))
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (IdentityRange n a) ” &&
  “ (IdentityRange i b) ”
  &&  (((out + ((n + i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out ((n + i) + 1) (3 * n))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (n + i) b)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)
  ** (intArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (IdentityRange n a) ” &&
  “ (IdentityRange n b) ” &&
  “ (TwiceModRange n i c) ”
  &&  (((out + (((2 * n) + i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (((2 * n) + i) + 1) (3 * n))
  ** (intArray.seg out (0 : Int) n a)
  ** (intArray.seg out n (2 * n) b)
  ** (intArray.seg out (2 * n) ((2 * n) + i) c)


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
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal
