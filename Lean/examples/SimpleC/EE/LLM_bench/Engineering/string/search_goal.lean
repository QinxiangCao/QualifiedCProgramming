import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.string.search_c_program
import SimpleC.EE.LLM_bench.Engineering.string.search_c_program_spec
import SimpleC.EE.LLM_bench.Engineering.string.string_h_program
import SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.string.search_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.string.search_c_program
open SimpleC.EE.LLM_bench.Engineering.string.string_h_program
open SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance search_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def memchr_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s n bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memchr_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) ≠ c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def memchr_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) ≠ c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memchr_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s n bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memchr_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (charArray.full s n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  (charArray.full s n bytes)
) ∨
(
forall (bytes : (List Int)) (c : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  emp
)

noncomputable def memchr_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (c : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))

noncomputable def memchr_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) ≠ c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  (charArray.full s n bytes)

noncomputable def memchr_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (0 : Int) s) ”
  &&  (charArray.full s n bytes)
) ∨
(
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (0 : Int) s) ”
  &&  emp
)

noncomputable def memchr_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (0 : Int) s)

noncomputable def memchr_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) = c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (s + (i * sizeof(CHAR))) s) ”
  &&  (charArray.full s n bytes)
) ∨
(
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) = c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (s + (i * sizeof(CHAR))) s) ”
  &&  emp
)

noncomputable def memchr_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) = c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (s + (i * sizeof(CHAR))) s)

noncomputable def memchr_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
|--
  “ (i < n) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i bytes (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n bytes)

noncomputable def strchr_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((0 : Int) <= c)) (PreH3 : (c <= 127)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strchr_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((0 : Int) <= c)) (PreH3 : (c <= 127)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strchr_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def strchr_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strchr_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strchr_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strchr_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (s : Int) (c : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((0 : Int) <= c)) (PreH3 : (c <= 127)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  str) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
) ∨
(
forall (str : (List Int)) (c : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((0 : Int) <= c)) (PreH3 : (c <= 127)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c)) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str))) ”
  &&  emp
)

noncomputable def strchr_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (c : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((0 : Int) <= c)) (PreH3 : (c <= 127)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))

noncomputable def strchr_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (c : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((0 : Int) <= c)) (PreH3 : (c <= 127)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str)))

noncomputable def strchr_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  str) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
) ∨
(
forall (str : (List Int)) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c)) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str))) ”
  &&  emp
)

noncomputable def strchr_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))

noncomputable def strchr_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str)))

noncomputable def strchr_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ( SimpleC.stdlib.string_lib.strchr_result  str c (0 : Int) s) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
) ∨
(
forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strchr_result  str c (0 : Int) s) ”
  &&  emp
)

noncomputable def strchr_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.strchr_result  str c (0 : Int) s)

noncomputable def strchr_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : (c = (0 : Int))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ( SimpleC.stdlib.string_lib.strchr_result  str c (s + (i * sizeof(CHAR))) s) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
) ∨
(
forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : (c = (0 : Int))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strchr_result  str (0 : Int) (s + (i * sizeof(CHAR))) s) ”
  &&  emp
)

noncomputable def strchr_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : (c = (0 : Int))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.strchr_result  str (0 : Int) (s + (i * sizeof(CHAR))) s)

noncomputable def strchr_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
|--
  “ ( SimpleC.stdlib.string_lib.strchr_result  str c (s + (i * sizeof(CHAR))) s) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
) ∨
(
forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strchr_result  str c (s + (i * sizeof(CHAR))) s) ”
  &&  emp
)

noncomputable def strchr_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.search_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str : (List Int)) (s : Int) (c : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) = c)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (str) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.strchr_result  str c (s + (i * sizeof(CHAR))) s)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_memchr_safety_wit_1 : memchr_safety_wit_1 (programVariables := programVariables)
  proof_of_memchr_safety_wit_2 : memchr_safety_wit_2 (programVariables := programVariables)
  proof_of_memchr_safety_wit_3 : memchr_safety_wit_3 (programVariables := programVariables)
  proof_of_memchr_safety_wit_4 : memchr_safety_wit_4 (programVariables := programVariables)
  proof_of_memchr_entail_wit_2 : memchr_entail_wit_2 (programVariables := programVariables)
  proof_of_memchr_partial_solve_wit_1 : memchr_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strchr_safety_wit_1 : strchr_safety_wit_1 (programVariables := programVariables)
  proof_of_strchr_safety_wit_2 : strchr_safety_wit_2 (programVariables := programVariables)
  proof_of_strchr_safety_wit_3 : strchr_safety_wit_3 (programVariables := programVariables)
  proof_of_strchr_safety_wit_4 : strchr_safety_wit_4 (programVariables := programVariables)
  proof_of_strchr_safety_wit_5 : strchr_safety_wit_5 (programVariables := programVariables)
  proof_of_strchr_safety_wit_6 : strchr_safety_wit_6 (programVariables := programVariables)
  proof_of_memchr_entail_wit_1 : memchr_entail_wit_1 (programVariables := programVariables)
  proof_of_memchr_return_wit_1 : memchr_return_wit_1 (programVariables := programVariables)
  proof_of_memchr_return_wit_2 : memchr_return_wit_2 (programVariables := programVariables)
  proof_of_strchr_entail_wit_1 : strchr_entail_wit_1 (programVariables := programVariables)
  proof_of_strchr_entail_wit_2 : strchr_entail_wit_2 (programVariables := programVariables)
  proof_of_strchr_return_wit_1 : strchr_return_wit_1 (programVariables := programVariables)
  proof_of_strchr_return_wit_2 : strchr_return_wit_2 (programVariables := programVariables)
  proof_of_strchr_return_wit_3 : strchr_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Engineering.string.search_goal
