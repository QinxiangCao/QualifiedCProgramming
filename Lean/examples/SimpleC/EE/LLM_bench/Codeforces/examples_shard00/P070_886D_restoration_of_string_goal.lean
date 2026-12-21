import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P070_886D_restoration_of_string_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) ,
forall (PreH1 : (Pre g)) (PreH2 : (1 <= ((@Zlength (List Int)) (g)))) (PreH3 : (((@Zlength (List Int)) (g)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) -> (((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) <= 100000)))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH6 : (n = ((@Zlength (List Int)) (g)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) < INT_MAX)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "used" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** (intArray.undef_full ( &( "prev" ) ) 26)
  ** (intArray.undef_full ( &( "next" ) ) 26)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (Pre g)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= 26)) (PreH10 : (((@Zlength Int) (next_prefix)) = i)) (PreH11 : (((@Zlength Int) (prev_prefix)) = i)) (PreH12 : (InitState next_prefix prev_prefix used_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) i prev_prefix)
  ** (intArray.undef_seg ( &( "prev" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (26 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 26) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) i prev_prefix)
  ** (intArray.undef_seg ( &( "prev" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) i prev_prefix)
  ** (intArray.undef_seg ( &( "prev" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (intArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) (prev_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (intArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) (prev_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (intArray.seg ( &( "next" ) ) (0 : Int) (i + 1) (next_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "next" ) ) (i + 1) 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) (prev_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (intArray.seg ( &( "next" ) ) (0 : Int) (i + 1) (next_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "next" ) ) (i + 1) 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) (prev_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  ((( &( "z" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) i prev_prefix)
  ** (intArray.undef_seg ( &( "prev" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (row_ptr : Int) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  ((( &( "last" ) )) # Int |->_)
  ** (intArray.full ( &( "seen" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (charPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (row_ptr : Int) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  ((( &( "last" ) )) # Int |->_)
  ** (intArray.full ( &( "seen" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (charPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (row_ptr : Int) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (row_ptr))
  ** ((( &( "last" ) )) # Int |-> ((-1)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (charPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
)

noncomputable def solver_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX) ”

noncomputable def solver_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH31 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 seen_l)
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH31 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 seen_l)
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH31 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last >= (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH2 : (last >= (0 : Int))) (PreH3 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH5 : (last <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (z <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (last >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (z >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (n = ((@Zlength (List Int)) (g)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (((@Zlength (List Int)) (rows)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z < n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH22 : ((-1) <= last)) (PreH23 : (last < 26)) (PreH24 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH25 : (((@Zlength Int) (next_l)) = 26)) (PreH26 : (((@Zlength Int) (prev_l)) = 26)) (PreH27 : (((@Zlength Int) (used_l)) = 26)) (PreH28 : (((@Zlength Int) (seen_l)) = 26)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH31 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH32 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH33 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) ≠ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

noncomputable def solver_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

noncomputable def solver_safety_wit_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_29_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

noncomputable def solver_safety_wit_31_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_31_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

noncomputable def solver_safety_wit_33_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((i + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_33_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : ((-1) <= last)) (PreH10 : (last < 26)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (seen_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g (z + 1) next_l prev_l used_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ ((z + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : ((-1) <= last)) (PreH10 : (last < 26)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (seen_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g (z + 1) next_l prev_l used_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  ((( &( "len" ) )) # Int |->_)
  ** (intArray.full ( &( "visited" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  ((( &( "start" ) )) # Int |->_)
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full ( &( "visited" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start <= 26)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= 26)) (PreH9 : (((@Zlength Int) (output_l)) = len)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : (((@Zlength Int) (visited_l)) = 26)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (26 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 26) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((97 + c) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (97 + c)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (charArray.seg out (0 : Int) (len + 1) (output_l ++ ((97 + c) :: (@List.nil Int))))
  ** (charArray.undef_seg out (len + 1) 64)
  ** (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ ((len + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len + 1)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (charArray.seg out (0 : Int) (len + 1) (output_l ++ ((97 + c) :: (@List.nil Int))))
  ** (charArray.undef_seg out (len + 1) 64)
  ** (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((start + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (start + 1)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) = (0 : Int))) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((start + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (start + 1)) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) = (0 : Int))) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((start + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (start + 1)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "start" ) )) # Int |-> (start))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 26)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= 26)) (PreH9 : (((@Zlength Int) (output_l)) = len)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : (((@Zlength Int) (visited_l)) = 26)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH18 : (CoverageScanState used_l visited_l c)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (26 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 26) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c used_l (0 : Int)) = (0 : Int))) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH20 : (CoverageScanState used_l visited_l c)) ,
  (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c used_l (0 : Int)) = (0 : Int))) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH20 : (CoverageScanState used_l visited_l c)) ,
  (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Int) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Int) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l)) ,
  (charArray.seg out (0 : Int) (len + 1) (output_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (len + 1) 64)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) ,
forall (PreH1 : (Pre g)) (PreH2 : (1 <= ((@Zlength (List Int)) (g)))) (PreH3 : (((@Zlength (List Int)) (g)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) -> (((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) <= 100000)))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH6 : (n = ((@Zlength (List Int)) (g)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) < INT_MAX)))) ,
  (intArray.full ( &( "used" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** (intArray.undef_full ( &( "prev" ) ) 26)
  ** (intArray.undef_full ( &( "next" ) ) 26)
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
|--
  EX next_prefix : (List Int), EX prev_prefix : (List Int), EX used_l : (List Int),
  “ (Pre g) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 26) ” &&
  “ (((@Zlength Int) (next_prefix)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (prev_prefix)) = (0 : Int)) ” &&
  “ (InitState next_prefix prev_prefix used_l) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) (0 : Int) next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) (0 : Int) 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) (0 : Int) prev_prefix)
  ** (intArray.undef_seg ( &( "prev" ) ) (0 : Int) 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) ,
forall (PreH1 : (Pre g)) (PreH2 : (1 <= ((@Zlength (List Int)) (g)))) (PreH3 : (((@Zlength (List Int)) (g)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) -> (((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) <= 100000)))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH6 : (n = ((@Zlength (List Int)) (g)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) < INT_MAX)))) ,
  TT && emp 
|--
  “ (InitState (@List.nil Int) (@List.nil Int) ((@repeat_Z Int) ((0 : Int)) (26))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) ,
forall (PreH1 : (Pre g)) (PreH2 : (1 <= ((@Zlength (List Int)) (g)))) (PreH3 : (((@Zlength (List Int)) (g)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) -> (((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) <= 100000)))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH6 : (n = ((@Zlength (List Int)) (g)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) < INT_MAX)))) ,
  (InitState (@List.nil Int) (@List.nil Int) ((@repeat_Z Int) ((0 : Int)) (26)))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) ,
forall (PreH1 : (Pre g)) (PreH2 : (1 <= ((@Zlength (List Int)) (g)))) (PreH3 : (((@Zlength (List Int)) (g)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) -> (((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) <= 100000)))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH6 : (n = ((@Zlength (List Int)) (g)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) < INT_MAX)))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) ,
forall (PreH1 : (Pre g)) (PreH2 : (1 <= ((@Zlength (List Int)) (g)))) (PreH3 : (((@Zlength (List Int)) (g)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) -> (((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) <= 100000)))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH6 : (n = ((@Zlength (List Int)) (g)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) < INT_MAX)))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) ,
forall (PreH1 : (Pre g)) (PreH2 : (1 <= ((@Zlength (List Int)) (g)))) (PreH3 : (((@Zlength (List Int)) (g)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) -> (((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) <= 100000)))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH6 : (n = ((@Zlength (List Int)) (g)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) < INT_MAX)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (intArray.seg ( &( "next" ) ) (0 : Int) (i + 1) (next_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "next" ) ) (i + 1) 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) (prev_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_prefix_2 : (List Int), EX prev_prefix_2 : (List Int), EX used_l_2 : (List Int),
  “ (Pre g) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 26) ” &&
  “ (((@Zlength Int) (next_prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (prev_prefix_2)) = (i + 1)) ” &&
  “ (InitState next_prefix_2 prev_prefix_2 used_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) (i + 1) next_prefix_2)
  ** (intArray.undef_seg ( &( "next" ) ) (i + 1) 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) prev_prefix_2)
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  TT && emp 
|--
  “ (InitState (next_prefix ++ ((-1) :: (@List.nil Int))) (prev_prefix ++ ((-1) :: (@List.nil Int))) used_l) ” &&
  “ (((@Zlength Int) ((prev_prefix ++ ((-1) :: (@List.nil Int))))) = (i + 1)) ” &&
  “ (((@Zlength Int) ((next_prefix ++ ((-1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (InitState (next_prefix ++ ((-1) :: (@List.nil Int))) (prev_prefix ++ ((-1) :: (@List.nil Int))) used_l)

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (((@Zlength Int) ((prev_prefix ++ ((-1) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (((@Zlength Int) ((next_prefix ++ ((-1) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) i prev_prefix)
  ** (intArray.undef_seg ( &( "prev" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l : (List Int), EX prev_l : (List Int), EX used_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g (0 : Int) next_l prev_l used_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  TT && emp 
|--
  “ (GraphBuildState g (0 : Int) next_prefix prev_prefix used_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_prefix) ((-1)))) ∧ (((@Znth Int) (k) (prev_prefix) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_prefix) ((-1)))) ∧ (((@Znth Int) (k) (next_prefix) ((-1))) < 26))) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (GraphBuildState g (0 : Int) next_prefix prev_prefix used_l)

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_prefix) ((-1)))) ∧ (((@Znth Int) (k) (prev_prefix) ((-1))) < 26)))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_prefix) ((-1)))) ∧ (((@Znth Int) (k) (next_prefix) ((-1))) < 26)))

noncomputable def solver_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (((@Zlength Int) (used_l)) = 26)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX row_ptr : Int,
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g z next_l_2 prev_l_2 used_l_2) ”
  &&  (charPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (z < n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (charArray.full row_ptr ((@Zlength Int) ((Znth z rows __default))) (Znth z rows __default))
|--
  (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
)

noncomputable def solver_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (z < n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (charArray.full row_ptr ((@Zlength Int) ((Znth z rows __default))) (Znth z rows __default))
|--
  (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (row_ptr : Int) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  (intArray.full ( &( "seen" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** (charPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (WordScanState g z (0 : Int) next_l_2 prev_l_2 used_l_2 seen_l (-1)) ”
  &&  (charPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  TT && emp 
|--
  “ (WordScanState g z (0 : Int) next_l prev_l used_l ((@repeat_Z Int) ((0 : Int)) (26)) (-1)) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (26)))) = 26) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  (WordScanState g z (0 : Int) next_l prev_l used_l ((@repeat_Z Int) ((0 : Int)) (26)) (-1))

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (26)))) = 26)

noncomputable def solver_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ”
  &&  ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX)) (PreH6 : (last >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (z >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX)) (PreH6 : (last >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (z >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX)) (PreH6 : (last >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (z >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1))) < 26))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))

noncomputable def solver_entail_wit_7_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1))) < 26)))

noncomputable def solver_entail_wit_7_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1))) < 26)))

noncomputable def solver_entail_wit_7_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26)

noncomputable def solver_entail_wit_7_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26)

noncomputable def solver_entail_wit_7_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26)

noncomputable def solver_entail_wit_7_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26)

noncomputable def solver_entail_wit_7_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1))) < 26))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))

noncomputable def solver_entail_wit_7_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1))) < 26)))

noncomputable def solver_entail_wit_7_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1))) < 26)))

noncomputable def solver_entail_wit_7_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26)

noncomputable def solver_entail_wit_7_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26)

noncomputable def solver_entail_wit_7_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26)

noncomputable def solver_entail_wit_7_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26)

noncomputable def solver_entail_wit_7_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))

noncomputable def solver_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1))) < 26))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))

noncomputable def solver_entail_wit_7_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1))) < 26)))

noncomputable def solver_entail_wit_7_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1))) < 26)))

noncomputable def solver_entail_wit_7_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26)

noncomputable def solver_entail_wit_7_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26)

noncomputable def solver_entail_wit_7_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26)

noncomputable def solver_entail_wit_7_3_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26)

noncomputable def solver_entail_wit_7_3_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))

noncomputable def solver_entail_wit_7_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1))) < 26))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))

noncomputable def solver_entail_wit_7_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1))) < 26)))

noncomputable def solver_entail_wit_7_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1))) < 26)))

noncomputable def solver_entail_wit_7_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26)

noncomputable def solver_entail_wit_7_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26)

noncomputable def solver_entail_wit_7_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26)

noncomputable def solver_entail_wit_7_4_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26)

noncomputable def solver_entail_wit_7_4_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))

noncomputable def solver_entail_wit_7_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) next_l prev_l ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (WordScanState g z (i + 1) next_l prev_l ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))

noncomputable def solver_entail_wit_7_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26)

noncomputable def solver_entail_wit_7_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26)

noncomputable def solver_entail_wit_7_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last < (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g (z + 1) next_l_2 prev_l_2 used_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
|--
  “ (GraphBuildState g (z + 1) next_l prev_l used_l) ”
  &&  (charPtrArray2.full words n rows)
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
|--
  “ (GraphBuildState g (z + 1) next_l prev_l used_l) ”

noncomputable def solver_entail_wit_8_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
|--
  (charPtrArray2.full words n rows)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z < n)) (PreH9 : ((-1) <= last)) (PreH10 : (last < 26)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (seen_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g (z + 1) next_l prev_l used_l)) ,
  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= (z + 1)) ” &&
  “ ((z + 1) <= n) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g (z + 1) next_l_2 prev_l_2 used_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (intArray.full ( &( "visited" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l : (List Int), EX output_l : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 26) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (0 : Int) visited_l output_l) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) (0 : Int) output_l)
  ** (charArray.undef_seg out (0 : Int) 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26)) (@List.nil Int)) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (26)))) = 26) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (TraversalState next_l prev_l used_l (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26)) (@List.nil Int))

noncomputable def solver_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (GraphBuildState g n next_l prev_l used_l)

noncomputable def solver_entail_wit_10_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (26)))) = 26)

noncomputable def solver_entail_wit_10_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < 26) ” &&
  “ ((-1) <= start) ” &&
  “ (start < 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (PathScanState next_l_2 prev_l_2 used_l_2 start start visited_l_2 output_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  TT && emp 
|--
  “ (PathScanState next_l prev_l used_l start start visited_l output_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (PathScanState next_l prev_l used_l start start visited_l output_l)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (intArray.full ( &( "next" ) ) 26 next_l)
  ** (charArray.seg out (0 : Int) (len + 1) (output_l ++ ((97 + c) :: (@List.nil Int))))
  ** (charArray.undef_seg out (len + 1) 64)
  ** (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < 26) ” &&
  “ ((-1) <= (Znth c next_l (0 : Int))) ” &&
  “ ((Znth c next_l (0 : Int)) < 26) ” &&
  “ ((0 : Int) <= (len + 1)) ” &&
  “ ((len + 1) <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = (len + 1)) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (PathScanState next_l_2 prev_l_2 used_l_2 start (Znth c next_l (0 : Int)) visited_l_2 output_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) (len + 1) output_l_2)
  ** (charArray.undef_seg out (len + 1) 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  TT && emp 
|--
  “ (PathScanState next_l prev_l used_l start (Znth c next_l (0 : Int)) ((@replace_Znth Int) (c) (1) (visited_l)) (output_l ++ ((97 + c) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (c) (1) (visited_l)))) = 26) ” &&
  “ (((@Zlength Int) ((output_l ++ ((97 + c) :: (@List.nil Int))))) = (len + 1)) ” &&
  “ ((len + 1) <= 26) ” &&
  “ ((Znth c next_l (0 : Int)) < 26) ” &&
  “ ((-1) <= (Znth c next_l (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (PathScanState next_l prev_l used_l start (Znth c next_l (0 : Int)) ((@replace_Znth Int) (c) (1) (visited_l)) (output_l ++ ((97 + c) :: (@List.nil Int))))

noncomputable def solver_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) (c) (1) (visited_l)))) = 26)

noncomputable def solver_entail_wit_12_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (((@Zlength Int) ((output_l ++ ((97 + c) :: (@List.nil Int))))) = (len + 1))

noncomputable def solver_entail_wit_12_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  ((len + 1) <= 26)

noncomputable def solver_entail_wit_12_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  ((Znth c next_l (0 : Int)) < 26)

noncomputable def solver_entail_wit_12_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  ((-1) <= (Znth c next_l (0 : Int)))

noncomputable def solver_entail_wit_13_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (c < (0 : Int))) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start < 26)) (PreH8 : ((-1) <= c)) (PreH9 : (c < 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < 26) ” &&
  “ ((-1) <= c) ” &&
  “ (c < 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (c < (0 : Int))) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start < 26)) (PreH8 : ((-1) <= c)) (PreH9 : (c < 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (c < (0 : Int))) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start < 26)) (PreH8 : ((-1) <= c)) (PreH9 : (c < 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)

noncomputable def solver_entail_wit_13_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < 26) ” &&
  “ ((-1) <= c) ” &&
  “ (c < 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)

noncomputable def solver_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))

noncomputable def solver_entail_wit_14_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))

noncomputable def solver_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) = (0 : Int))) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) = (0 : Int))) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) = (0 : Int))) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)

noncomputable def solver_entail_wit_14_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2) ” &&
  “ (CoverageScanState used_l_2 visited_l_2 (0 : Int)) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l (0 : Int)) ” &&
  “ (TraversalState next_l prev_l used_l 26 visited_l output_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (CoverageScanState used_l visited_l (0 : Int))

noncomputable def solver_entail_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (TraversalState next_l prev_l used_l 26 visited_l output_l)

noncomputable def solver_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : (c >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH19 : (CoverageScanState used_l visited_l c)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (SuccessfulTraversal g next_l_2 prev_l_2 used_l_2 visited_l_2 output_l_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : (c >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH19 : (CoverageScanState used_l visited_l c)) ,
  TT && emp 
|--
  “ (SuccessfulTraversal g next_l prev_l used_l visited_l output_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : (c >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH19 : (CoverageScanState used_l visited_l c)) ,
  (SuccessfulTraversal g next_l prev_l used_l visited_l output_l)

noncomputable def solver_entail_wit_17_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c used_l (0 : Int)) = (0 : Int))) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH20 : (CoverageScanState used_l visited_l c)) ,
  (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2) ” &&
  “ (CoverageScanState used_l_2 visited_l_2 (c + 1)) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c used_l (0 : Int)) = (0 : Int))) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH20 : (CoverageScanState used_l visited_l c)) ,
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l (c + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_17_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c used_l (0 : Int)) = (0 : Int))) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH20 : (CoverageScanState used_l visited_l c)) ,
  (CoverageScanState used_l visited_l (c + 1))

noncomputable def solver_entail_wit_17_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2) ” &&
  “ (CoverageScanState used_l_2 visited_l_2 (c + 1)) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (charArray.seg out (0 : Int) len output_l_2)
  ** (charArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l (c + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_17_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (CoverageScanState used_l visited_l (c + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Int) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l)) ,
  (charArray.seg out (0 : Int) (len + 1) (output_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (len + 1) 64)
  ** (charPtrArray2.full words n rows)
|--
  EX result : (List Int),
  “ (1 = 1) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g ((@Option.some (List Int)) (result))) ” &&
  “ (((@Zlength Int) (result)) < 64) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out (((@Zlength Int) (result)) + 1) (result ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (result)) + 1) 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Int) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l)) ,
  (charArray.seg out (0 : Int) (len + 1) (output_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (len + 1) 64)
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g ((@Option.some (List Int)) (result))) ” &&
  “ (((@Zlength Int) (result)) < 64) ”
  &&  (charArray.full out (((@Zlength Int) (result)) + 1) (result ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (result)) + 1) 64)
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (charPtrArray2.full words n rows)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out written «partial»)
  ** (charArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (charArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (charArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) ≠ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out written «partial»)
  ** (charArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) ≠ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (charArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

noncomputable def solver_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out written «partial»)
  ** (charArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (charArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

noncomputable def solver_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out written «partial»)
  ** (charArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (charArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

noncomputable def solver_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH31 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out written «partial»)
  ** (charArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH31 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (charArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) i prev_prefix)
  ** (intArray.undef_seg ( &( "prev" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (i < 26) ” &&
  “ (Pre g) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= 26) ” &&
  “ (((@Zlength Int) (next_prefix)) = i) ” &&
  “ (((@Zlength Int) (prev_prefix)) = i) ” &&
  “ (InitState next_prefix prev_prefix used_l) ”
  &&  (((( &( "prev" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) i prev_prefix)
  ** (intArray.full ( &( "used" ) ) 26 used_l)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (intArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) (prev_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.undef_seg ( &( "next" ) ) i 26)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ (i < 26) ” &&
  “ (Pre g) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= 26) ” &&
  “ (((@Zlength Int) (next_prefix)) = i) ” &&
  “ (((@Zlength Int) (prev_prefix)) = i) ” &&
  “ (InitState next_prefix prev_prefix used_l) ”
  &&  (((( &( "next" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "next" ) ) (i + 1) 26)
  ** (intArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) (prev_prefix ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (intArray.full ( &( "used" ) ) 26 used_l)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) ,
  (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ”
  &&  (((saved_s + (i * sizeof(CHAR)))) # Char |-> ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int))))
  ** (charArray.missing_i saved_s i (0 : Int) (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((saved_s + (i * sizeof(CHAR)))) # Char |-> ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int))))
  ** (charArray.missing_i saved_s i (0 : Int) (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "used" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "used" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 used_l)
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "seen" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int))))
  ** (intArray.missing_i ( &( "seen" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 seen_l)
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z < n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH31 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 seen_l)
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "seen" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "seen" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 seen_l)
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last >= (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int |-> ((Znth last next_l (0 : Int))))
  ** (intArray.missing_i ( &( "next" ) ) last (0 : Int) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH2 : (last >= (0 : Int))) (PreH3 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH5 : (last <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (z <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (last >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (z >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (n = ((@Zlength (List Int)) (g)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (((@Zlength (List Int)) (rows)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z < n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH22 : ((-1) <= last)) (PreH23 : (last < 26)) (PreH24 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH25 : (((@Zlength Int) (next_l)) = 26)) (PreH26 : (((@Zlength Int) (prev_l)) = 26)) (PreH27 : (((@Zlength Int) (used_l)) = 26)) (PreH28 : (((@Zlength Int) (seen_l)) = 26)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH31 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH32 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH33 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((Znth last next_l (0 : Int)) >= (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int |-> ((Znth last next_l (0 : Int))))
  ** (intArray.missing_i ( &( "next" ) ) last (0 : Int) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ ((Znth last next_l (0 : Int)) >= (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "prev" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))))
  ** (intArray.missing_i ( &( "prev" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH2 : (last >= (0 : Int))) (PreH3 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH5 : (last <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (z <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (last >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (z >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (n = ((@Zlength (List Int)) (g)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (((@Zlength (List Int)) (rows)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z < n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH22 : ((-1) <= last)) (PreH23 : (last < 26)) (PreH24 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH25 : (((@Zlength Int) (next_l)) = 26)) (PreH26 : (((@Zlength Int) (prev_l)) = 26)) (PreH27 : (((@Zlength Int) (used_l)) = 26)) (PreH28 : (((@Zlength Int) (seen_l)) = 26)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH31 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH32 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH33 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((Znth last next_l (0 : Int)) < (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "prev" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))))
  ** (intArray.missing_i ( &( "prev" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) < (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "prev" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))))
  ** (intArray.missing_i ( &( "prev" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ ((Znth last next_l (0 : Int)) >= (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "prev" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))))
  ** (intArray.missing_i ( &( "prev" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) < (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "next" ) ) last (0 : Int) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ ((Znth last next_l (0 : Int)) >= (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "next" ) ) last (0 : Int) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ ((Znth last next_l (0 : Int)) >= (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "next" ) ) last (0 : Int) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) < (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "next" ) ) last (0 : Int) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) < (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "prev" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "prev" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z < n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ ((Znth last next_l (0 : Int)) >= (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "prev" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "prev" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z < n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ ((Znth last next_l (0 : Int)) >= (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "prev" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "prev" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) < (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)
|--
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) < (0 : Int)) ” &&
  “ ((Znth last next_l (0 : Int)) < (0 : Int)) ” &&
  “ (last >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) < 26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last < 26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int)) ”
  &&  (((( &( "prev" ) ) + (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "prev" ) ) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (intArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (intArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (charArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (charArray.undef_full out 64)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (start < 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (start < 26) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (TraversalState next_l prev_l used_l start visited_l output_l) ”
  &&  (((( &( "used" ) ) + (start * sizeof(INT)))) # Int |-> ((Znth start used_l (0 : Int))))
  ** (intArray.missing_i ( &( "used" ) ) start (0 : Int) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((Znth start used_l (0 : Int)) ≠ (0 : Int)) ” &&
  “ (start < 26) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (TraversalState next_l prev_l used_l start visited_l output_l) ”
  &&  (((( &( "prev" ) ) + (start * sizeof(INT)))) # Int |-> ((Znth start prev_l (0 : Int))))
  ** (intArray.missing_i ( &( "prev" ) ) start (0 : Int) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (c >= (0 : Int))) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start < 26)) (PreH8 : ((-1) <= c)) (PreH9 : (c < 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (c >= (0 : Int)) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < 26) ” &&
  “ ((-1) <= c) ” &&
  “ (c < 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (PathScanState next_l prev_l used_l start c visited_l output_l) ”
  &&  (((( &( "visited" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c visited_l (0 : Int))))
  ** (intArray.missing_i ( &( "visited" ) ) c (0 : Int) 26 visited_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((Znth c visited_l (0 : Int)) = (0 : Int)) ” &&
  “ (c >= (0 : Int)) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < 26) ” &&
  “ ((-1) <= c) ” &&
  “ (c < 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (PathScanState next_l prev_l used_l start c visited_l output_l) ”
  &&  (((( &( "visited" ) ) + (c * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "visited" ) ) c (0 : Int) 26 visited_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((Znth c visited_l (0 : Int)) = (0 : Int)) ” &&
  “ (c >= (0 : Int)) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < 26) ” &&
  “ ((-1) <= c) ” &&
  “ (c < 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (PathScanState next_l prev_l used_l start c visited_l output_l) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (len + 1) 64)
  ** (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charArray.seg out (0 : Int) len output_l)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (charArray.seg out (0 : Int) (len + 1) (output_l ++ ((97 + c) :: (@List.nil Int))))
  ** (charArray.undef_seg out (len + 1) 64)
  ** (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  “ ((Znth c visited_l (0 : Int)) = (0 : Int)) ” &&
  “ (c >= (0 : Int)) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start < 26) ” &&
  “ ((-1) <= c) ” &&
  “ (c < 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (PathScanState next_l prev_l used_l start c visited_l output_l) ”
  &&  (((( &( "next" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c next_l (0 : Int))))
  ** (intArray.missing_i ( &( "next" ) ) c (0 : Int) 26 next_l)
  ** (charArray.seg out (0 : Int) (len + 1) (output_l ++ ((97 + c) :: (@List.nil Int))))
  ** (charArray.undef_seg out (len + 1) 64)
  ** (intArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : (c < 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH19 : (CoverageScanState used_l visited_l c)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (c < 26) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (TraversalState next_l prev_l used_l 26 visited_l output_l) ” &&
  “ (CoverageScanState used_l visited_l c) ”
  &&  (((( &( "used" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c used_l (0 : Int))))
  ** (intArray.missing_i ( &( "used" ) ) c (0 : Int) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)

noncomputable def solver_partial_solve_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH20 : (CoverageScanState used_l visited_l c)) ,
  (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ ((Znth c used_l (0 : Int)) ≠ (0 : Int)) ” &&
  “ (c < 26) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26))) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (TraversalState next_l prev_l used_l 26 visited_l output_l) ” &&
  “ (CoverageScanState used_l visited_l c) ”
  &&  (((( &( "visited" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c visited_l (0 : Int))))
  ** (intArray.missing_i ( &( "visited" ) ) c (0 : Int) 26 visited_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)

noncomputable def solver_partial_solve_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Int) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)
  ** (charArray.undef_seg out len 64)
|--
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = len) ” &&
  “ (SuccessfulTraversal g next_l prev_l used_l visited_l output_l) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (len + 1) 64)
  ** (charPtrArray2.full words n rows)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
  ** (intArray.full ( &( "visited" ) ) 26 visited_l)
  ** (charArray.seg out (0 : Int) len output_l)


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
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
  proof_of_solver_safety_wit_60 : solver_safety_wit_60 (programVariables := programVariables)
  proof_of_solver_safety_wit_61 : solver_safety_wit_61 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_4 : solver_entail_wit_7_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_5 : solver_entail_wit_7_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)
  proof_of_solver_entail_wit_16 : solver_entail_wit_16 (programVariables := programVariables)
  proof_of_solver_entail_wit_17_1 : solver_entail_wit_17_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_17_2 : solver_entail_wit_17_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_4 : solver_return_wit_4 (programVariables := programVariables)
  proof_of_solver_return_wit_5 : solver_return_wit_5 (programVariables := programVariables)
  proof_of_solver_return_wit_6 : solver_return_wit_6 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal
